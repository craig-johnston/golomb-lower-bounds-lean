import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t198821 : CertTree := (.conflictDup 1 4 8 11)
theorem t198821_ok : checkTreeNode 12 85 14 [2,1,13,6,8,10,5,12,9,7,4] [] [] t198821 = true := by
  decide +kernel
def t198820 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t198820_ok : checkTreeNode 12 85 14 [2,1,0,6,8,10,5,12,9,7,4] [13] [] t198820 = true := by
  decide +kernel
def t180434 : CertTree := (.conflictDup 4 6 8 10)
theorem t180434_ok : checkTreeNode 12 85 13 [2,1,0,6,10,9,5,8,12,7,4] [] [] t180434 = true := by
  decide +kernel
def t180433 : CertTree := (.conflictDup 1 3 6 8)
theorem t180433_ok : checkTreeNode 12 85 13 [2,1,12,6,10,9,5,8,0,7,4] [] [] t180433 = true := by
  decide +kernel
def t180432 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180432_ok : checkTreeNode 12 85 13 [2,1,0,6,10,9,5,8,0,7,4] [12] [] t180432 = true := by
  decide +kernel
def t180431 : CertTree := (.conflictDup 4 7 8 11)
theorem t180431_ok : checkTreeNode 12 85 13 [2,1,0,6,10,8,5,9,12,7,4] [] [] t180431 = true := by
  decide +kernel
def t180430 : CertTree := (.conflictDup 1 3 5 7)
theorem t180430_ok : checkTreeNode 12 85 13 [2,1,12,6,10,8,5,9,0,7,4] [] [] t180430 = true := by
  decide +kernel
def t180429 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180429_ok : checkTreeNode 12 85 13 [2,1,0,6,10,8,5,9,0,7,4] [12] [] t180429 = true := by
  decide +kernel
def t180428 : CertTree := (.branch false t198820 [(2,t198821)])
theorem t180428_ok : checkTreeNode 12 85 13 [2,1,0,6,8,10,5,12,9,7,4] [] [] t180428 = true := by
  dsimp only [t180428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198820_ok,t198821_ok]
  decide +kernel
def t180427 : CertTree := (.conflictDup 0 3 5 7)
theorem t180427_ok : checkTreeNode 12 85 13 [2,1,12,6,8,10,5,0,9,7,4] [] [] t180427 = true := by
  decide +kernel
def t180426 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180426_ok : checkTreeNode 12 85 13 [2,1,0,6,8,10,5,0,9,7,4] [12] [] t180426 = true := by
  decide +kernel
def t148905 : CertTree := (.branch false t180432 [(2,t180433),(8,t180434)])
theorem t148905_ok : checkTreeNode 12 85 12 [2,1,0,6,10,9,5,8,0,7,4] [] [] t148905 = true := by
  dsimp only [t148905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180432_ok,t180433_ok,t180434_ok]
  decide +kernel
def t148904 : CertTree := (.branch false t180429 [(2,t180430),(8,t180431)])
theorem t148904_ok : checkTreeNode 12 85 12 [2,1,0,6,10,8,5,9,0,7,4] [] [] t148904 = true := by
  dsimp only [t148904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180429_ok,t180430_ok,t180431_ok]
  decide +kernel
def t148903 : CertTree := (.branch false t180426 [(2,t180427),(7,t180428)])
theorem t148903_ok : checkTreeNode 12 85 12 [2,1,0,6,8,10,5,0,9,7,4] [] [] t148903 = true := by
  dsimp only [t148903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180426_ok,t180427_ok,t180428_ok]
  decide +kernel
def t148902 : CertTree := (.conflictDup 6 8 8 10)
theorem t148902_ok : checkTreeNode 12 85 12 [2,1,0,6,8,10,5,11,7,9,4] [] [] t148902 = true := by
  decide +kernel
def t148901 : CertTree := (.conflictDup 0 4 8 11)
theorem t148901_ok : checkTreeNode 12 85 12 [2,1,11,6,8,10,5,0,7,9,4] [] [] t148901 = true := by
  decide +kernel
def t148900 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t148900_ok : checkTreeNode 12 85 12 [2,1,0,6,8,10,5,0,7,9,4] [11] [] t148900 = true := by
  decide +kernel
def t109445 : CertTree := (.conflictDup 6 8 8 10)
theorem t109445_ok : checkTreeNode 12 85 11 [2,1,0,6,0,9,5,10,8,7,4] [] [] t109445 = true := by
  decide +kernel
def t109444 : CertTree := (.conflictDup 4 6 8 11)
theorem t109444_ok : checkTreeNode 12 85 11 [2,1,0,6,10,9,5,0,8,7,4] [] [] t109444 = true := by
  decide +kernel
def t109443 : CertTree := (.conflictDup 1 3 9 11)
theorem t109443_ok : checkTreeNode 12 85 11 [2,1,10,6,0,9,5,0,8,7,4] [] [] t109443 = true := by
  decide +kernel
def t109442 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109442_ok : checkTreeNode 12 85 11 [2,1,0,6,0,9,5,0,8,7,4] [10] [] t109442 = true := by
  decide +kernel
def t109441 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t109441_ok : checkTreeNode 12 85 11 [2,1,0,6,0,9,5,8,10,7,4] [] [] t109441 = true := by
  decide +kernel
def t109440 : CertTree := (.advance 9 11 t148905)
theorem t109440_ok : checkTreeNode 12 85 11 [2,1,0,6,10,9,5,8,0,7,4] [] [] t109440 = true := by
  dsimp only [t109440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148905_ok]
  decide +kernel
def t109439 : CertTree := (.conflictDup 1 3 9 11)
theorem t109439_ok : checkTreeNode 12 85 11 [2,1,10,6,0,9,5,8,0,7,4] [] [] t109439 = true := by
  decide +kernel
def t109438 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t109438_ok : checkTreeNode 12 85 11 [2,1,0,6,0,9,5,8,0,7,4] [10] [] t109438 = true := by
  decide +kernel
def t109437 : CertTree := (.dual 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] [])
theorem t109437_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,5,10,9,7,4] [] [] t109437 = true := by
  decide +kernel
def t109436 : CertTree := (.conflictDup 3 5 8 10)
theorem t109436_ok : checkTreeNode 12 85 11 [2,1,0,6,10,8,5,0,9,7,4] [] [] t109436 = true := by
  decide +kernel
def t109435 : CertTree := (.conflictDup 1 3 9 11)
theorem t109435_ok : checkTreeNode 12 85 11 [2,1,10,6,0,8,5,0,9,7,4] [] [] t109435 = true := by
  decide +kernel
def t109434 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109434_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,5,0,9,7,4] [10] [] t109434 = true := by
  decide +kernel
def t109433 : CertTree := (.dual 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] [])
theorem t109433_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,5,9,10,7,4] [] [] t109433 = true := by
  decide +kernel
def t109432 : CertTree := (.advance 9 11 t148904)
theorem t109432_ok : checkTreeNode 12 85 11 [2,1,0,6,10,8,5,9,0,7,4] [] [] t109432 = true := by
  dsimp only [t109432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148904_ok]
  decide +kernel
def t109431 : CertTree := (.conflictDup 1 3 9 11)
theorem t109431_ok : checkTreeNode 12 85 11 [2,1,10,6,0,8,5,9,0,7,4] [] [] t109431 = true := by
  decide +kernel
def t109430 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t109430_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,5,9,0,7,4] [10] [] t109430 = true := by
  decide +kernel
def t109429 : CertTree := (.conflictDup 4 6 8 10)
theorem t109429_ok : checkTreeNode 12 85 11 [2,1,0,6,9,8,5,0,10,7,4] [] [] t109429 = true := by
  decide +kernel
def t109428 : CertTree := (.conflictDup 3 5 6 8)
theorem t109428_ok : checkTreeNode 12 85 11 [2,1,0,6,9,8,5,10,0,7,4] [] [] t109428 = true := by
  decide +kernel
def t109427 : CertTree := (.conflictDup 1 3 9 11)
theorem t109427_ok : checkTreeNode 12 85 11 [2,1,10,6,9,8,5,0,0,7,4] [] [] t109427 = true := by
  decide +kernel
def t109426 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t109426_ok : checkTreeNode 12 85 11 [2,1,0,6,9,8,5,0,0,7,4] [10] [] t109426 = true := by
  decide +kernel
def t109425 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t109425_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,5,10,9,7,4] [] [] t109425 = true := by
  decide +kernel
def t109424 : CertTree := (.advance 9 11 t148903)
theorem t109424_ok : checkTreeNode 12 85 11 [2,1,0,6,8,10,5,0,9,7,4] [] [] t109424 = true := by
  dsimp only [t109424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148903_ok]
  decide +kernel
def t109423 : CertTree := (.conflictDup 1 3 9 11)
theorem t109423_ok : checkTreeNode 12 85 11 [2,1,10,6,8,0,5,0,9,7,4] [] [] t109423 = true := by
  decide +kernel
def t109422 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t109422_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,5,0,9,7,4] [10] [] t109422 = true := by
  decide +kernel
def t109421 : CertTree := (.conflictDup 6 8 8 10)
theorem t109421_ok : checkTreeNode 12 85 11 [2,1,0,6,0,9,5,10,7,8,4] [] [] t109421 = true := by
  decide +kernel
def t109420 : CertTree := (.conflictDup 4 6 8 11)
theorem t109420_ok : checkTreeNode 12 85 11 [2,1,0,6,10,9,5,0,7,8,4] [] [] t109420 = true := by
  decide +kernel
def t109419 : CertTree := (.conflictDup 0 4 8 11)
theorem t109419_ok : checkTreeNode 12 85 11 [2,1,10,6,0,9,5,0,7,8,4] [] [] t109419 = true := by
  decide +kernel
def t109418 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109418_ok : checkTreeNode 12 85 11 [2,1,0,6,0,9,5,0,7,8,4] [10] [] t109418 = true := by
  decide +kernel
def t109417 : CertTree := (.conflictDup 4 6 8 10)
theorem t109417_ok : checkTreeNode 12 85 11 [2,1,0,6,9,8,5,0,7,10,4] [] [] t109417 = true := by
  decide +kernel
def t109416 : CertTree := (.conflictDup 4 6 7 9)
theorem t109416_ok : checkTreeNode 12 85 11 [2,1,0,6,9,8,5,10,7,0,4] [] [] t109416 = true := by
  decide +kernel
def t109415 : CertTree := (.conflictDup 0 3 5 7)
theorem t109415_ok : checkTreeNode 12 85 11 [2,1,10,6,9,8,5,0,7,0,4] [] [] t109415 = true := by
  decide +kernel
def t109414 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109414_ok : checkTreeNode 12 85 11 [2,1,0,6,9,8,5,0,7,0,4] [10] [] t109414 = true := by
  decide +kernel
def t109413 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t109413_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,5,10,7,9,4] [] [] t109413 = true := by
  decide +kernel
def t109412 : CertTree := (.branch false t148900 [(2,t148901),(7,t148902)])
theorem t109412_ok : checkTreeNode 12 85 11 [2,1,0,6,8,10,5,0,7,9,4] [] [] t109412 = true := by
  dsimp only [t109412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148900_ok,t148901_ok,t148902_ok]
  decide +kernel
def t109411 : CertTree := (.conflictDup 0 3 9 11)
theorem t109411_ok : checkTreeNode 12 85 11 [2,1,10,6,8,0,5,0,7,9,4] [] [] t109411 = true := by
  decide +kernel
def t109410 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t109410_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,5,0,7,9,4] [10] [] t109410 = true := by
  decide +kernel
def t109409 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t109409_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,5,10,8,9,4] [] [] t109409 = true := by
  decide +kernel
def t109408 : CertTree := (.conflictDup 4 6 8 10)
theorem t109408_ok : checkTreeNode 12 85 11 [2,1,0,6,10,7,5,0,8,9,4] [] [] t109408 = true := by
  decide +kernel
def t109407 : CertTree := (.conflictDup 0 3 9 11)
theorem t109407_ok : checkTreeNode 12 85 11 [2,1,10,6,0,7,5,0,8,9,4] [] [] t109407 = true := by
  decide +kernel
def t109406 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109406_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,5,0,8,9,4] [10] [] t109406 = true := by
  decide +kernel
def t109405 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t109405_ok : checkTreeNode 12 85 11 [2,1,0,6,7,0,5,10,9,8,4] [] [] t109405 = true := by
  decide +kernel
def t109404 : CertTree := (.conflictDup 4 6 8 10)
theorem t109404_ok : checkTreeNode 12 85 11 [2,1,0,6,7,10,5,0,9,8,4] [] [] t109404 = true := by
  decide +kernel
def t109403 : CertTree := (.conflictDup 1 4 8 10)
theorem t109403_ok : checkTreeNode 12 85 11 [2,1,10,6,7,0,5,0,9,8,4] [] [] t109403 = true := by
  decide +kernel
def t109402 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t109402_ok : checkTreeNode 12 85 11 [2,1,0,6,7,0,5,0,9,8,4] [10] [] t109402 = true := by
  decide +kernel
def t109401 : CertTree := (.conflictDup 3 6 8 11)
theorem t109401_ok : checkTreeNode 12 85 11 [2,1,0,6,7,9,5,0,10,8,4] [] [] t109401 = true := by
  decide +kernel
def t109400 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t109400_ok : checkTreeNode 12 85 11 [2,1,0,6,7,9,5,10,0,8,4] [] [] t109400 = true := by
  decide +kernel
def t109399 : CertTree := (.conflictDup 2 4 4 6)
theorem t109399_ok : checkTreeNode 12 85 11 [2,1,10,6,7,9,5,0,0,8,4] [] [] t109399 = true := by
  decide +kernel
def t109398 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t109398_ok : checkTreeNode 12 85 11 [2,1,0,6,7,9,5,0,0,8,4] [10] [] t109398 = true := by
  decide +kernel
def t71608 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t71608_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,5,9,8,7,4] [] [] t71608 = true := by
  decide +kernel
def t71607 : CertTree := (.branch false t109442 [(2,t109443),(4,t109444),(7,t109445)])
theorem t71607_ok : checkTreeNode 12 85 10 [2,1,0,6,0,9,5,0,8,7,4] [] [] t71607 = true := by
  dsimp only [t71607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109442_ok,t109443_ok,t109444_ok,t109445_ok]
  decide +kernel
def t71606 : CertTree := (.conflictDup 3 5 8 10)
theorem t71606_ok : checkTreeNode 12 85 10 [2,1,0,6,9,0,5,0,8,7,4] [] [] t71606 = true := by
  decide +kernel
def t71605 : CertTree := (.conflictDup 2 4 8 10)
theorem t71605_ok : checkTreeNode 12 85 10 [2,1,9,6,0,0,5,0,8,7,4] [] [] t71605 = true := by
  decide +kernel
def t71604 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t71604_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,5,0,8,7,4] [9] [] t71604 = true := by
  decide +kernel
def t71603 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t71603_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,5,8,9,7,4] [] [] t71603 = true := by
  decide +kernel
def t71602 : CertTree := (.branch false t109438 [(2,t109439),(4,t109440),(8,t109441)])
theorem t71602_ok : checkTreeNode 12 85 10 [2,1,0,6,0,9,5,8,0,7,4] [] [] t71602 = true := by
  dsimp only [t71602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109438_ok,t109439_ok,t109440_ok,t109441_ok]
  decide +kernel
def t71601 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t71601_ok : checkTreeNode 12 85 10 [2,1,0,6,9,0,5,8,0,7,4] [] [] t71601 = true := by
  decide +kernel
def t71600 : CertTree := (.dual 10003 [(1429,p 0x172d281293913452902946),(4285,p 0x1a294a)] [])
theorem t71600_ok : checkTreeNode 12 85 10 [2,1,9,6,0,0,5,8,0,7,4] [] [] t71600 = true := by
  decide +kernel
def t71599 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t71599_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,5,8,0,7,4] [9] [] t71599 = true := by
  decide +kernel
def t71598 : CertTree := (.branch false t109434 [(2,t109435),(4,t109436),(7,t109437)])
theorem t71598_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,5,0,9,7,4] [] [] t71598 = true := by
  dsimp only [t71598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109434_ok,t109435_ok,t109436_ok,t109437_ok]
  decide +kernel
def t71597 : CertTree := (.branch false t109430 [(2,t109431),(4,t109432),(8,t109433)])
theorem t71597_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,5,9,0,7,4] [] [] t71597 = true := by
  dsimp only [t71597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109430_ok,t109431_ok,t109432_ok,t109433_ok]
  decide +kernel
def t71596 : CertTree := (.branch false t109426 [(2,t109427),(7,t109428),(8,t109429)])
theorem t71596_ok : checkTreeNode 12 85 10 [2,1,0,6,9,8,5,0,0,7,4] [] [] t71596 = true := by
  dsimp only [t71596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109426_ok,t109427_ok,t109428_ok,t109429_ok]
  decide +kernel
def t71595 : CertTree := (.dual 5 [(1,p 0xbaa420e21061e3148)] [])
theorem t71595_ok : checkTreeNode 12 85 10 [2,1,9,6,0,8,5,0,0,7,4] [] [] t71595 = true := by
  decide +kernel
def t71594 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t71594_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,5,0,0,7,4] [9] [] t71594 = true := by
  decide +kernel
def t71593 : CertTree := (.branch false t109422 [(2,t109423),(5,t109424),(7,t109425)])
theorem t71593_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,5,0,9,7,4] [] [] t71593 = true := by
  dsimp only [t71593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109422_ok,t109423_ok,t109424_ok,t109425_ok]
  decide +kernel
def t71592 : CertTree := (.conflictDup 3 5 6 8)
theorem t71592_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,5,9,0,7,4] [] [] t71592 = true := by
  decide +kernel
def t71591 : CertTree := (.conflictDup 3 5 5 7)
theorem t71591_ok : checkTreeNode 12 85 10 [2,1,0,6,8,9,5,0,0,7,4] [] [] t71591 = true := by
  decide +kernel
def t71590 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t71590_ok : checkTreeNode 12 85 10 [2,1,9,6,8,0,5,0,0,7,4] [] [] t71590 = true := by
  decide +kernel
def t71589 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t71589_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,5,0,0,7,4] [9] [] t71589 = true := by
  decide +kernel
def t71588 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t71588_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,5,9,7,8,4] [] [] t71588 = true := by
  decide +kernel
def t71587 : CertTree := (.branch false t109418 [(2,t109419),(4,t109420),(7,t109421)])
theorem t71587_ok : checkTreeNode 12 85 10 [2,1,0,6,0,9,5,0,7,8,4] [] [] t71587 = true := by
  dsimp only [t71587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109418_ok,t109419_ok,t109420_ok,t109421_ok]
  decide +kernel
def t71586 : CertTree := (.conflictDup 3 5 8 10)
theorem t71586_ok : checkTreeNode 12 85 10 [2,1,0,6,9,0,5,0,7,8,4] [] [] t71586 = true := by
  decide +kernel
def t71585 : CertTree := (.conflictDup 0 3 9 11)
theorem t71585_ok : checkTreeNode 12 85 10 [2,1,9,6,0,0,5,0,7,8,4] [] [] t71585 = true := by
  decide +kernel
def t71584 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t71584_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,5,0,7,8,4] [9] [] t71584 = true := by
  decide +kernel
def t71583 : CertTree := (.conflictDup 5 7 9 11)
theorem t71583_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,5,0,7,9,4] [] [] t71583 = true := by
  decide +kernel
def t71582 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71582_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,5,9,7,0,4] [] [] t71582 = true := by
  decide +kernel
def t71581 : CertTree := (.branch false t109414 [(2,t109415),(7,t109416),(9,t109417)])
theorem t71581_ok : checkTreeNode 12 85 10 [2,1,0,6,9,8,5,0,7,0,4] [] [] t71581 = true := by
  dsimp only [t71581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109414_ok,t109415_ok,t109416_ok,t109417_ok]
  decide +kernel
def t71580 : CertTree := (.dual 9998 [(333,p 0x2e5a925c941c4a0c3c72903146),(667,p 0x172d49264a0e21061a3148),(667,p 0xb96a49321071a3148),(666,p 0xb96a49321071a2948)] [])
theorem t71580_ok : checkTreeNode 12 85 10 [2,1,9,6,0,8,5,0,7,0,4] [] [] t71580 = true := by
  decide +kernel
def t71579 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t71579_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,5,0,7,0,4] [9] [] t71579 = true := by
  decide +kernel
def t71578 : CertTree := (.branch false t109410 [(2,t109411),(5,t109412),(7,t109413)])
theorem t71578_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,5,0,7,9,4] [] [] t71578 = true := by
  dsimp only [t71578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109410_ok,t109411_ok,t109412_ok,t109413_ok]
  decide +kernel
def t71577 : CertTree := (.conflictDup 3 5 6 8)
theorem t71577_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,5,9,7,0,4] [] [] t71577 = true := by
  decide +kernel
def t71576 : CertTree := (.conflictDup 3 5 5 7)
theorem t71576_ok : checkTreeNode 12 85 10 [2,1,0,6,8,9,5,0,7,0,4] [] [] t71576 = true := by
  decide +kernel
def t71575 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t71575_ok : checkTreeNode 12 85 10 [2,1,9,6,8,0,5,0,7,0,4] [] [] t71575 = true := by
  decide +kernel
def t71574 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t71574_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,5,0,7,0,4] [9] [] t71574 = true := by
  decide +kernel
def t71573 : CertTree := (.conflictDup 5 7 9 11)
theorem t71573_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,5,7,0,9,4] [] [] t71573 = true := by
  decide +kernel
def t71572 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71572_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,5,7,9,0,4] [] [] t71572 = true := by
  decide +kernel
def t71571 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t71571_ok : checkTreeNode 12 85 10 [2,1,0,6,9,8,5,7,0,0,4] [] [] t71571 = true := by
  decide +kernel
def t71570 : CertTree := (.conflictDup 0 3 6 8)
theorem t71570_ok : checkTreeNode 12 85 10 [2,1,9,6,0,8,5,7,0,0,4] [] [] t71570 = true := by
  decide +kernel
def t71569 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t71569_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,5,7,0,0,4] [9] [] t71569 = true := by
  decide +kernel
def t71568 : CertTree := (.branch false t109406 [(2,t109407),(4,t109408),(7,t109409)])
theorem t71568_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,5,0,8,9,4] [] [] t71568 = true := by
  dsimp only [t71568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109406_ok,t109407_ok,t109408_ok,t109409_ok]
  decide +kernel
def t71567 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71567_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,5,9,8,0,4] [] [] t71567 = true := by
  decide +kernel
def t71566 : CertTree := (.dual 14 [(1,p 0xb96a4972d0714830941442083c718830c2)] [])
theorem t71566_ok : checkTreeNode 12 85 10 [2,1,0,6,9,7,5,0,8,0,4] [] [] t71566 = true := by
  decide +kernel
def t71565 : CertTree := (.conflictDup 0 3 5 7)
theorem t71565_ok : checkTreeNode 12 85 10 [2,1,9,6,0,7,5,0,8,0,4] [] [] t71565 = true := by
  decide +kernel
def t71564 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t71564_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,5,0,8,0,4] [9] [] t71564 = true := by
  decide +kernel
def t71563 : CertTree := (.conflictDup 6 8 9 11)
theorem t71563_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,5,8,0,9,4] [] [] t71563 = true := by
  decide +kernel
def t71562 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71562_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,5,8,9,0,4] [] [] t71562 = true := by
  decide +kernel
def t71561 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t71561_ok : checkTreeNode 12 85 10 [2,1,0,6,9,7,5,8,0,0,4] [] [] t71561 = true := by
  decide +kernel
def t71560 : CertTree := (.conflictDup 0 3 5 7)
theorem t71560_ok : checkTreeNode 12 85 10 [2,1,9,6,0,7,5,8,0,0,4] [] [] t71560 = true := by
  decide +kernel
def t71559 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t71559_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,5,8,0,0,4] [9] [] t71559 = true := by
  decide +kernel
def t71558 : CertTree := (.branch false t109402 [(2,t109403),(5,t109404),(7,t109405)])
theorem t71558_ok : checkTreeNode 12 85 10 [2,1,0,6,7,0,5,0,9,8,4] [] [] t71558 = true := by
  dsimp only [t71558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109402_ok,t109403_ok,t109404_ok,t109405_ok]
  decide +kernel
def t71557 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t71557_ok : checkTreeNode 12 85 10 [2,1,0,6,7,0,5,9,0,8,4] [] [] t71557 = true := by
  decide +kernel
def t71556 : CertTree := (.branch false t109398 [(2,t109399),(7,t109400),(8,t109401)])
theorem t71556_ok : checkTreeNode 12 85 10 [2,1,0,6,7,9,5,0,0,8,4] [] [] t71556 = true := by
  dsimp only [t71556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109398_ok,t109399_ok,t109400_ok,t109401_ok]
  decide +kernel
def t71555 : CertTree := (.conflictDup 0 3 9 11)
theorem t71555_ok : checkTreeNode 12 85 10 [2,1,9,6,7,0,5,0,0,8,4] [] [] t71555 = true := by
  decide +kernel
def t71554 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t71554_ok : checkTreeNode 12 85 10 [2,1,0,6,7,0,5,0,0,8,4] [9] [] t71554 = true := by
  decide +kernel
def t71553 : CertTree := (.conflictDup 3 5 9 11)
theorem t71553_ok : checkTreeNode 12 85 10 [2,1,0,6,7,0,5,0,8,9,4] [] [] t71553 = true := by
  decide +kernel
def t71552 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t71552_ok : checkTreeNode 12 85 10 [2,1,0,6,7,0,5,9,8,0,4] [] [] t71552 = true := by
  decide +kernel
def t71551 : CertTree := (.dual 10000 [(741,p 0x5cb524b948389418420a2c518828c2),(370,p 0x2e5a925c941c420c2c518828c2)] [])
theorem t71551_ok : checkTreeNode 12 85 10 [2,1,0,6,7,9,5,0,8,0,4] [] [] t71551 = true := by
  decide +kernel
def t71550 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t71550_ok : checkTreeNode 12 85 10 [2,1,9,6,7,0,5,0,8,0,4] [] [] t71550 = true := by
  decide +kernel
def t71549 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t71549_ok : checkTreeNode 12 85 10 [2,1,0,6,7,0,5,0,8,0,4] [9] [] t71549 = true := by
  decide +kernel
def t38433 : CertTree := (.branch false t71604 [(2,t71605),(4,t71606),(5,t71607),(7,t71608)])
theorem t38433_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,5,0,8,7,4] [] [] t38433 = true := by
  dsimp only [t38433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71604_ok,t71605_ok,t71606_ok,t71607_ok,t71608_ok]
  decide +kernel
def t38432 : CertTree := (.branch false t71599 [(2,t71600),(4,t71601),(5,t71602),(8,t71603)])
theorem t38432_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,5,8,0,7,4] [] [] t38432 = true := by
  dsimp only [t38432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71599_ok,t71600_ok,t71601_ok,t71602_ok,t71603_ok]
  decide +kernel
def t38431 : CertTree := (.branch false t71594 [(2,t71595),(4,t71596),(7,t71597),(8,t71598)])
theorem t38431_ok : checkTreeNode 12 85 9 [2,1,0,6,0,8,5,0,0,7,4] [] [] t38431 = true := by
  dsimp only [t38431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71594_ok,t71595_ok,t71596_ok,t71597_ok,t71598_ok]
  decide +kernel
def t38430 : CertTree := (.branch false t71589 [(2,t71590),(5,t71591),(7,t71592),(8,t71593)])
theorem t38430_ok : checkTreeNode 12 85 9 [2,1,0,6,8,0,5,0,0,7,4] [] [] t38430 = true := by
  dsimp only [t38430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71589_ok,t71590_ok,t71591_ok,t71592_ok,t71593_ok]
  decide +kernel
def t38429 : CertTree := (.conflictDup 0 3 9 11)
theorem t38429_ok : checkTreeNode 12 85 9 [2,1,8,6,0,0,5,0,0,7,4] [] [] t38429 = true := by
  decide +kernel
def t38428 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t38428_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,5,0,0,7,4] [8] [] t38428 = true := by
  decide +kernel
def t38427 : CertTree := (.branch false t71584 [(2,t71585),(4,t71586),(5,t71587),(7,t71588)])
theorem t38427_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,5,0,7,8,4] [] [] t38427 = true := by
  dsimp only [t38427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71584_ok,t71585_ok,t71586_ok,t71587_ok,t71588_ok]
  decide +kernel
def t38426 : CertTree := (.dual 9 [(1,p 0x172d4916a40b51c99e39482c518828c2)] [])
theorem t38426_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,5,8,7,0,4] [] [] t38426 = true := by
  decide +kernel
def t38425 : CertTree := (.branch false t71579 [(2,t71580),(4,t71581),(7,t71582),(9,t71583)])
theorem t38425_ok : checkTreeNode 12 85 9 [2,1,0,6,0,8,5,0,7,0,4] [] [] t38425 = true := by
  dsimp only [t38425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71579_ok,t71580_ok,t71581_ok,t71582_ok,t71583_ok]
  decide +kernel
def t38424 : CertTree := (.branch false t71574 [(2,t71575),(5,t71576),(7,t71577),(9,t71578)])
theorem t38424_ok : checkTreeNode 12 85 9 [2,1,0,6,8,0,5,0,7,0,4] [] [] t38424 = true := by
  dsimp only [t38424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71574_ok,t71575_ok,t71576_ok,t71577_ok,t71578_ok]
  decide +kernel
def t38423 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t38423_ok : checkTreeNode 12 85 9 [2,1,8,6,0,0,5,0,7,0,4] [] [] t38423 = true := by
  decide +kernel
def t38422 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t38422_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,5,0,7,0,4] [8] [] t38422 = true := by
  decide +kernel
def t38421 : CertTree := (.conflictDup 6 8 9 11)
theorem t38421_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,5,7,0,8,4] [] [] t38421 = true := by
  decide +kernel
def t38420 : CertTree := (.dual 9 [(1,p 0x172d4916a40b51c99e39482c518828c2)] [])
theorem t38420_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,5,7,8,0,4] [] [] t38420 = true := by
  decide +kernel
def t38419 : CertTree := (.branch false t71569 [(2,t71570),(4,t71571),(8,t71572),(9,t71573)])
theorem t38419_ok : checkTreeNode 12 85 9 [2,1,0,6,0,8,5,7,0,0,4] [] [] t38419 = true := by
  dsimp only [t38419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71569_ok,t71570_ok,t71571_ok,t71572_ok,t71573_ok]
  decide +kernel
def t38418 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t38418_ok : checkTreeNode 12 85 9 [2,1,0,6,8,0,5,7,0,0,4] [] [] t38418 = true := by
  decide +kernel
def t38417 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4d11ca40c51852882942),(1,p 0x5d72d281293913c62902946),(2,p 0x175cb4a089e3148),(3,p 0x5cb4a479a2948),(1,p 0x2d4a1a294a)] [])
theorem t38417_ok : checkTreeNode 12 85 9 [2,1,8,6,0,0,5,7,0,0,4] [] [] t38417 = true := by
  decide +kernel
def t38416 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t38416_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,5,7,0,0,4] [8] [] t38416 = true := by
  decide +kernel
def t38415 : CertTree := (.conflictDup 5 7 9 11)
theorem t38415_ok : checkTreeNode 12 85 9 [2,1,0,6,0,7,5,0,0,8,4] [] [] t38415 = true := by
  decide +kernel
def t38414 : CertTree := (.branch false t71564 [(2,t71565),(4,t71566),(7,t71567),(9,t71568)])
theorem t38414_ok : checkTreeNode 12 85 9 [2,1,0,6,0,7,5,0,8,0,4] [] [] t38414 = true := by
  dsimp only [t38414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71564_ok,t71565_ok,t71566_ok,t71567_ok,t71568_ok]
  decide +kernel
def t38413 : CertTree := (.branch false t71559 [(2,t71560),(4,t71561),(8,t71562),(9,t71563)])
theorem t38413_ok : checkTreeNode 12 85 9 [2,1,0,6,0,7,5,8,0,0,4] [] [] t38413 = true := by
  dsimp only [t38413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71559_ok,t71560_ok,t71561_ok,t71562_ok,t71563_ok]
  decide +kernel
def t38412 : CertTree := (.dual 10005 [(667,p 0x175d72d0716830941442083c718838c2),(1333,p 0x2e4a52)] [])
theorem t38412_ok : checkTreeNode 12 85 9 [2,1,0,6,8,7,5,0,0,0,4] [] [] t38412 = true := by
  decide +kernel
def t38411 : CertTree := (.dual 48 [(2,p 0x175d72d071283111ca40c51852882942),(1,p 0x5d75c941c420c3c62902946),(2,p 0x2ebae420e21061e3148),(3,p 0x175d121071a2948),(1,p 0x16a508420294a)] [])
theorem t38411_ok : checkTreeNode 12 85 9 [2,1,8,6,0,7,5,0,0,0,4] [] [] t38411 = true := by
  decide +kernel
def t38410 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t38410_ok : checkTreeNode 12 85 9 [2,1,0,6,0,7,5,0,0,0,4] [8] [] t38410 = true := by
  decide +kernel
def t38409 : CertTree := (.branch false t71554 [(2,t71555),(5,t71556),(7,t71557),(8,t71558)])
theorem t38409_ok : checkTreeNode 12 85 9 [2,1,0,6,7,0,5,0,0,8,4] [] [] t38409 = true := by
  dsimp only [t38409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71554_ok,t71555_ok,t71556_ok,t71557_ok,t71558_ok]
  decide +kernel
def t38408 : CertTree := (.branch false t71549 [(2,t71550),(5,t71551),(7,t71552),(9,t71553)])
theorem t38408_ok : checkTreeNode 12 85 9 [2,1,0,6,7,0,5,0,8,0,4] [] [] t38408 = true := by
  dsimp only [t38408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71549_ok,t71550_ok,t71551_ok,t71552_ok,t71553_ok]
  decide +kernel
def t38407 : CertTree := (.conflictDup 3 5 6 8)
theorem t38407_ok : checkTreeNode 12 85 9 [2,1,0,6,7,0,5,8,0,0,4] [] [] t38407 = true := by
  decide +kernel
def t38406 : CertTree := (.conflictDup 3 5 5 7)
theorem t38406_ok : checkTreeNode 12 85 9 [2,1,0,6,7,8,5,0,0,0,4] [] [] t38406 = true := by
  decide +kernel
def t38405 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t38405_ok : checkTreeNode 12 85 9 [2,1,8,6,7,0,5,0,0,0,4] [] [] t38405 = true := by
  decide +kernel
def t38404 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t38404_ok : checkTreeNode 12 85 9 [2,1,0,6,7,0,5,0,0,0,4] [8] [] t38404 = true := by
  decide +kernel
def t19175 : CertTree := (.branch false t38428 [(2,t38429),(4,t38430),(5,t38431),(7,t38432),(8,t38433)])
theorem t19175_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,5,0,0,7,4] [] [] t19175 = true := by
  dsimp only [t19175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38428_ok,t38429_ok,t38430_ok,t38431_ok,t38432_ok,t38433_ok]
  decide +kernel
def t19174 : CertTree := (.branch false t38422 [(2,t38423),(4,t38424),(5,t38425),(7,t38426),(9,t38427)])
theorem t19174_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,5,0,7,0,4] [] [] t19174 = true := by
  dsimp only [t19174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38422_ok,t38423_ok,t38424_ok,t38425_ok,t38426_ok,t38427_ok]
  decide +kernel
def t19173 : CertTree := (.branch false t38416 [(2,t38417),(4,t38418),(5,t38419),(8,t38420),(9,t38421)])
theorem t19173_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,5,7,0,0,4] [] [] t19173 = true := by
  dsimp only [t19173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38416_ok,t38417_ok,t38418_ok,t38419_ok,t38420_ok,t38421_ok]
  decide +kernel
def t19172 : CertTree := (.branch false t38410 [(2,t38411),(4,t38412),(7,t38413),(8,t38414),(9,t38415)])
theorem t19172_ok : checkTreeNode 12 85 8 [2,1,0,6,0,7,5,0,0,0,4] [] [] t19172 = true := by
  dsimp only [t19172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38410_ok,t38411_ok,t38412_ok,t38413_ok,t38414_ok,t38415_ok]
  decide +kernel
def t19171 : CertTree := (.branch false t38404 [(2,t38405),(5,t38406),(7,t38407),(8,t38408),(9,t38409)])
theorem t19171_ok : checkTreeNode 12 85 8 [2,1,0,6,7,0,5,0,0,0,4] [] [] t19171 = true := by
  dsimp only [t19171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38404_ok,t38405_ok,t38406_ok,t38407_ok,t38408_ok,t38409_ok]
  decide +kernel
def t19170 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4d11ca40c51852882942),(1,p 0xbaeb9283913c62902946),(2,p 0x5d75c841c89e3148),(3,p 0x5d744841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t19170_ok : checkTreeNode 12 85 8 [2,1,7,6,0,0,5,0,0,0,4] [] [] t19170 = true := by
  decide +kernel
def t19169 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t19169_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,5,0,0,0,4] [7] [] t19169 = true := by
  decide +kernel
def t8870 : CertTree := (.branch false t19169 [(2,t19170),(4,t19171),(5,t19172),(7,t19173),(8,t19174),(9,t19175)])
theorem t8870_ok : checkTreeNode 12 85 7 [2,1,0,6,0,0,5,0,0,0,4] [] [] t8870 = true := by
  dsimp only [t8870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19169_ok,t19170_ok,t19171_ok,t19172_ok,t19173_ok,t19174_ok,t19175_ok]
  decide +kernel
end Pure12L85
