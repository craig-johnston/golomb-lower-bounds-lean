import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t186675 : CertTree := (.conflictDup 3 6 6 9)
theorem t186675_ok : checkTreeNode 12 85 14 [1,2,0,6,9,10,8,13,4,7,5] [] [] t186675 = true := by
  decide +kernel
def t186674 : CertTree := (.conflictDup 0 3 8 11)
theorem t186674_ok : checkTreeNode 12 85 14 [1,2,13,6,9,10,8,0,4,7,5] [] [] t186674 = true := by
  decide +kernel
def t186673 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186673_ok : checkTreeNode 12 85 14 [1,2,0,6,9,10,8,0,4,7,5] [13] [] t186673 = true := by
  decide +kernel
def t186672 : CertTree := (.conflictDup 5 7 7 10)
theorem t186672_ok : checkTreeNode 12 85 14 [1,2,0,6,9,8,13,10,4,7,5] [] [] t186672 = true := by
  decide +kernel
def t186671 : CertTree := (.conflictDup 0 3 8 11)
theorem t186671_ok : checkTreeNode 12 85 14 [1,2,13,6,9,8,0,10,4,7,5] [] [] t186671 = true := by
  decide +kernel
def t186670 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186670_ok : checkTreeNode 12 85 14 [1,2,0,6,9,8,0,10,4,7,5] [13] [] t186670 = true := by
  decide +kernel
def t186669 : CertTree := (.conflictDup 4 6 7 9)
theorem t186669_ok : checkTreeNode 12 85 14 [1,2,0,6,9,8,10,13,4,7,5] [] [] t186669 = true := by
  decide +kernel
def t186668 : CertTree := (.conflictDup 0 3 8 11)
theorem t186668_ok : checkTreeNode 12 85 14 [1,2,13,6,9,8,10,0,4,7,5] [] [] t186668 = true := by
  decide +kernel
def t186667 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186667_ok : checkTreeNode 12 85 14 [1,2,0,6,9,8,10,0,4,7,5] [13] [] t186667 = true := by
  decide +kernel
def t186666 : CertTree := (.conflictDup 3 6 7 10)
theorem t186666_ok : checkTreeNode 12 85 14 [1,2,0,6,8,10,9,13,4,7,5] [] [] t186666 = true := by
  decide +kernel
def t186665 : CertTree := (.conflictDup 0 3 8 11)
theorem t186665_ok : checkTreeNode 12 85 14 [1,2,13,6,8,10,9,0,4,7,5] [] [] t186665 = true := by
  decide +kernel
def t186664 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186664_ok : checkTreeNode 12 85 14 [1,2,0,6,8,10,9,0,4,7,5] [13] [] t186664 = true := by
  decide +kernel
def t186663 : CertTree := (.conflictDup 4 6 7 9)
theorem t186663_ok : checkTreeNode 12 85 14 [1,2,0,6,8,9,10,13,4,7,5] [] [] t186663 = true := by
  decide +kernel
def t186662 : CertTree := (.conflictDup 0 3 8 11)
theorem t186662_ok : checkTreeNode 12 85 14 [1,2,13,6,8,9,10,0,4,7,5] [] [] t186662 = true := by
  decide +kernel
def t186661 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186661_ok : checkTreeNode 12 85 14 [1,2,0,6,8,9,10,0,4,7,5] [13] [] t186661 = true := by
  decide +kernel
def t157882 : CertTree := (.branch false t186673 [(2,t186674),(7,t186675)])
theorem t157882_ok : checkTreeNode 12 85 13 [1,2,0,6,9,10,8,0,4,7,5] [] [] t157882 = true := by
  dsimp only [t157882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186673_ok,t186674_ok,t186675_ok]
  decide +kernel
def t157881 : CertTree := (.branch false t186670 [(2,t186671),(6,t186672)])
theorem t157881_ok : checkTreeNode 12 85 13 [1,2,0,6,9,8,0,10,4,7,5] [] [] t157881 = true := by
  dsimp only [t157881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186670_ok,t186671_ok,t186672_ok]
  decide +kernel
def t157880 : CertTree := (.branch false t186667 [(2,t186668),(7,t186669)])
theorem t157880_ok : checkTreeNode 12 85 13 [1,2,0,6,9,8,10,0,4,7,5] [] [] t157880 = true := by
  dsimp only [t157880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186667_ok,t186668_ok,t186669_ok]
  decide +kernel
def t157879 : CertTree := (.branch false t186664 [(2,t186665),(7,t186666)])
theorem t157879_ok : checkTreeNode 12 85 13 [1,2,0,6,8,10,9,0,4,7,5] [] [] t157879 = true := by
  dsimp only [t157879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186664_ok,t186665_ok,t186666_ok]
  decide +kernel
def t157878 : CertTree := (.branch false t186661 [(2,t186662),(7,t186663)])
theorem t157878_ok : checkTreeNode 12 85 13 [1,2,0,6,8,9,10,0,4,7,5] [] [] t157878 = true := by
  dsimp only [t157878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186661_ok,t186662_ok,t186663_ok]
  decide +kernel
def t118046 : CertTree := (.advance 9 11 t157882)
theorem t118046_ok : checkTreeNode 12 85 12 [1,2,0,6,9,10,8,0,4,7,5] [] [] t118046 = true := by
  dsimp only [t118046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157882_ok]
  decide +kernel
def t118045 : CertTree := (.advance 9 11 t157881)
theorem t118045_ok : checkTreeNode 12 85 12 [1,2,0,6,9,8,0,10,4,7,5] [] [] t118045 = true := by
  dsimp only [t118045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157881_ok]
  decide +kernel
def t118044 : CertTree := (.advance 9 11 t157880)
theorem t118044_ok : checkTreeNode 12 85 12 [1,2,0,6,9,8,10,0,4,7,5] [] [] t118044 = true := by
  dsimp only [t118044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157880_ok]
  decide +kernel
def t118043 : CertTree := (.advance 9 11 t157879)
theorem t118043_ok : checkTreeNode 12 85 12 [1,2,0,6,8,10,9,0,4,7,5] [] [] t118043 = true := by
  dsimp only [t118043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157879_ok]
  decide +kernel
def t118042 : CertTree := (.advance 9 11 t157878)
theorem t118042_ok : checkTreeNode 12 85 12 [1,2,0,6,8,9,10,0,4,7,5] [] [] t118042 = true := by
  dsimp only [t118042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157878_ok]
  decide +kernel
def t118041 : CertTree := (.conflictDup 5 7 7 9)
theorem t118041_ok : checkTreeNode 12 85 12 [1,2,0,6,10,7,8,11,4,9,5] [] [] t118041 = true := by
  decide +kernel
def t118040 : CertTree := (.conflictDup 0 3 9 11)
theorem t118040_ok : checkTreeNode 12 85 12 [1,2,11,6,10,7,8,0,4,9,5] [] [] t118040 = true := by
  decide +kernel
def t118039 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t118039_ok : checkTreeNode 12 85 12 [1,2,0,6,10,7,8,0,4,9,5] [11] [] t118039 = true := by
  decide +kernel
def t80440 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t80440_ok : checkTreeNode 12 85 11 [1,2,0,6,0,9,8,10,4,7,5] [] [] t80440 = true := by
  decide +kernel
def t80439 : CertTree := (.conflictDup 3 5 8 11)
theorem t80439_ok : checkTreeNode 12 85 11 [1,2,0,6,10,9,8,0,4,7,5] [] [] t80439 = true := by
  decide +kernel
def t80438 : CertTree := (.conflictDup 1 3 9 11)
theorem t80438_ok : checkTreeNode 12 85 11 [1,2,10,6,0,9,8,0,4,7,5] [] [] t80438 = true := by
  decide +kernel
def t80437 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80437_ok : checkTreeNode 12 85 11 [1,2,0,6,0,9,8,0,4,7,5] [10] [] t80437 = true := by
  decide +kernel
def t80436 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t80436_ok : checkTreeNode 12 85 11 [1,2,0,6,9,0,8,10,4,7,5] [] [] t80436 = true := by
  decide +kernel
def t80435 : CertTree := (.advance 8 10 t118046)
theorem t80435_ok : checkTreeNode 12 85 11 [1,2,0,6,9,10,8,0,4,7,5] [] [] t80435 = true := by
  dsimp only [t80435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118046_ok]
  decide +kernel
def t80434 : CertTree := (.conflictDup 1 3 9 11)
theorem t80434_ok : checkTreeNode 12 85 11 [1,2,10,6,9,0,8,0,4,7,5] [] [] t80434 = true := by
  decide +kernel
def t80433 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80433_ok : checkTreeNode 12 85 11 [1,2,0,6,9,0,8,0,4,7,5] [10] [] t80433 = true := by
  decide +kernel
def t80432 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t80432_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,9,10,4,7,5] [] [] t80432 = true := by
  decide +kernel
def t80431 : CertTree := (.conflictDup 3 5 8 11)
theorem t80431_ok : checkTreeNode 12 85 11 [1,2,0,6,10,8,9,0,4,7,5] [] [] t80431 = true := by
  decide +kernel
def t80430 : CertTree := (.conflictDup 1 3 9 11)
theorem t80430_ok : checkTreeNode 12 85 11 [1,2,10,6,0,8,9,0,4,7,5] [] [] t80430 = true := by
  decide +kernel
def t80429 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80429_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,9,0,4,7,5] [10] [] t80429 = true := by
  decide +kernel
def t80428 : CertTree := (.advance 8 10 t118045)
theorem t80428_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,0,10,4,7,5] [] [] t80428 = true := by
  dsimp only [t80428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118045_ok]
  decide +kernel
def t80427 : CertTree := (.advance 8 10 t118044)
theorem t80427_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,10,0,4,7,5] [] [] t80427 = true := by
  dsimp only [t80427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118044_ok]
  decide +kernel
def t80426 : CertTree := (.conflictDup 1 3 9 11)
theorem t80426_ok : checkTreeNode 12 85 11 [1,2,10,6,9,8,0,0,4,7,5] [] [] t80426 = true := by
  decide +kernel
def t80425 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t80425_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,0,0,4,7,5] [10] [] t80425 = true := by
  decide +kernel
def t80424 : CertTree := (.conflictDup 3 5 7 9)
theorem t80424_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,9,10,4,7,5] [] [] t80424 = true := by
  decide +kernel
def t80423 : CertTree := (.advance 8 10 t118043)
theorem t80423_ok : checkTreeNode 12 85 11 [1,2,0,6,8,10,9,0,4,7,5] [] [] t80423 = true := by
  dsimp only [t80423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118043_ok]
  decide +kernel
def t80422 : CertTree := (.conflictDup 1 3 9 11)
theorem t80422_ok : checkTreeNode 12 85 11 [1,2,10,6,8,0,9,0,4,7,5] [] [] t80422 = true := by
  decide +kernel
def t80421 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80421_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,9,0,4,7,5] [10] [] t80421 = true := by
  decide +kernel
def t80420 : CertTree := (.conflictDup 3 5 7 9)
theorem t80420_ok : checkTreeNode 12 85 11 [1,2,0,6,8,9,0,10,4,7,5] [] [] t80420 = true := by
  decide +kernel
def t80419 : CertTree := (.advance 8 10 t118042)
theorem t80419_ok : checkTreeNode 12 85 11 [1,2,0,6,8,9,10,0,4,7,5] [] [] t80419 = true := by
  dsimp only [t80419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118042_ok]
  decide +kernel
def t80418 : CertTree := (.conflictDup 1 3 9 11)
theorem t80418_ok : checkTreeNode 12 85 11 [1,2,10,6,8,9,0,0,4,7,5] [] [] t80418 = true := by
  decide +kernel
def t80417 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t80417_ok : checkTreeNode 12 85 11 [1,2,0,6,8,9,0,0,4,7,5] [10] [] t80417 = true := by
  decide +kernel
def t80416 : CertTree := (.conflictDup 6 8 8 11)
theorem t80416_ok : checkTreeNode 12 85 11 [1,2,0,6,0,9,7,10,4,8,5] [] [] t80416 = true := by
  decide +kernel
def t80415 : CertTree := (.conflictDup 3 5 5 7)
theorem t80415_ok : checkTreeNode 12 85 11 [1,2,0,6,10,9,7,0,4,8,5] [] [] t80415 = true := by
  decide +kernel
def t80414 : CertTree := (.conflictDup 0 3 9 11)
theorem t80414_ok : checkTreeNode 12 85 11 [1,2,10,6,0,9,7,0,4,8,5] [] [] t80414 = true := by
  decide +kernel
def t80413 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80413_ok : checkTreeNode 12 85 11 [1,2,0,6,0,9,7,0,4,8,5] [10] [] t80413 = true := by
  decide +kernel
def t80412 : CertTree := (.conflictDup 6 8 8 11)
theorem t80412_ok : checkTreeNode 12 85 11 [1,2,0,6,9,0,7,10,4,8,5] [] [] t80412 = true := by
  decide +kernel
def t80411 : CertTree := (.conflictDup 5 7 8 11)
theorem t80411_ok : checkTreeNode 12 85 11 [1,2,0,6,9,10,7,0,4,8,5] [] [] t80411 = true := by
  decide +kernel
def t80410 : CertTree := (.conflictDup 0 3 9 11)
theorem t80410_ok : checkTreeNode 12 85 11 [1,2,10,6,9,0,7,0,4,8,5] [] [] t80410 = true := by
  decide +kernel
def t80409 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80409_ok : checkTreeNode 12 85 11 [1,2,0,6,9,0,7,0,4,8,5] [10] [] t80409 = true := by
  decide +kernel
def t80408 : CertTree := (.conflictDup 7 9 9 11)
theorem t80408_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,7,10,4,9,5] [] [] t80408 = true := by
  decide +kernel
def t80407 : CertTree := (.conflictDup 4 6 8 11)
theorem t80407_ok : checkTreeNode 12 85 11 [1,2,0,6,10,8,7,0,4,9,5] [] [] t80407 = true := by
  decide +kernel
def t80406 : CertTree := (.conflictDup 1 4 8 11)
theorem t80406_ok : checkTreeNode 12 85 11 [1,2,10,6,0,8,7,0,4,9,5] [] [] t80406 = true := by
  decide +kernel
def t80405 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80405_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,7,0,4,9,5] [10] [] t80405 = true := by
  decide +kernel
def t80404 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t80404_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,9,10,4,8,5] [] [] t80404 = true := by
  decide +kernel
def t80403 : CertTree := (.conflictDup 4 6 8 11)
theorem t80403_ok : checkTreeNode 12 85 11 [1,2,0,6,10,7,9,0,4,8,5] [] [] t80403 = true := by
  decide +kernel
def t80402 : CertTree := (.conflictDup 0 3 9 11)
theorem t80402_ok : checkTreeNode 12 85 11 [1,2,10,6,0,7,9,0,4,8,5] [] [] t80402 = true := by
  decide +kernel
def t80401 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80401_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,9,0,4,8,5] [10] [] t80401 = true := by
  decide +kernel
def t80400 : CertTree := (.conflictDup 3 6 7 10)
theorem t80400_ok : checkTreeNode 12 85 11 [1,2,0,6,9,7,0,10,4,8,5] [] [] t80400 = true := by
  decide +kernel
def t80399 : CertTree := (.conflictDup 5 7 8 11)
theorem t80399_ok : checkTreeNode 12 85 11 [1,2,0,6,9,7,10,0,4,8,5] [] [] t80399 = true := by
  decide +kernel
def t80398 : CertTree := (.conflictDup 0 3 9 11)
theorem t80398_ok : checkTreeNode 12 85 11 [1,2,10,6,9,7,0,0,4,8,5] [] [] t80398 = true := by
  decide +kernel
def t80397 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t80397_ok : checkTreeNode 12 85 11 [1,2,0,6,9,7,0,0,4,8,5] [10] [] t80397 = true := by
  decide +kernel
def t80396 : CertTree := (.conflictDup 7 9 9 11)
theorem t80396_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,8,10,4,9,5] [] [] t80396 = true := by
  decide +kernel
def t80395 : CertTree := (.branch false t118039 [(2,t118040),(7,t118041)])
theorem t80395_ok : checkTreeNode 12 85 11 [1,2,0,6,10,7,8,0,4,9,5] [] [] t80395 = true := by
  dsimp only [t80395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118039_ok,t118040_ok,t118041_ok]
  decide +kernel
def t80394 : CertTree := (.conflictDup 1 4 8 11)
theorem t80394_ok : checkTreeNode 12 85 11 [1,2,10,6,0,7,8,0,4,9,5] [] [] t80394 = true := by
  decide +kernel
def t80393 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80393_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,8,0,4,9,5] [10] [] t80393 = true := by
  decide +kernel
def t80392 : CertTree := (.conflictDup 4 6 9 11)
theorem t80392_ok : checkTreeNode 12 85 11 [1,2,0,6,8,7,0,9,4,10,5] [] [] t80392 = true := by
  decide +kernel
def t80391 : CertTree := (.dual 9998 [(357,p 0x172d4916a40b51c5a8c34618830c2),(476,p 0x5cb5245a9034618830c2),(3572,p 0x5294)] [])
theorem t80391_ok : checkTreeNode 12 85 11 [1,2,0,6,8,7,10,9,4,0,5] [] [] t80391 = true := by
  decide +kernel
def t80390 : CertTree := (.conflictDup 0 3 7 9)
theorem t80390_ok : checkTreeNode 12 85 11 [1,2,10,6,8,7,0,9,4,0,5] [] [] t80390 = true := by
  decide +kernel
def t80389 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t80389_ok : checkTreeNode 12 85 11 [1,2,0,6,8,7,0,9,4,0,5] [10] [] t80389 = true := by
  decide +kernel
def t80388 : CertTree := (.conflictDup 4 6 9 11)
theorem t80388_ok : checkTreeNode 12 85 11 [1,2,0,6,8,7,9,0,4,10,5] [] [] t80388 = true := by
  decide +kernel
def t80387 : CertTree := (.conflictDup 3 5 7 9)
theorem t80387_ok : checkTreeNode 12 85 11 [1,2,0,6,8,7,9,10,4,0,5] [] [] t80387 = true := by
  decide +kernel
def t80386 : CertTree := (.conflictDup 2 4 5 7)
theorem t80386_ok : checkTreeNode 12 85 11 [1,2,10,6,8,7,9,0,4,0,5] [] [] t80386 = true := by
  decide +kernel
def t80385 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t80385_ok : checkTreeNode 12 85 11 [1,2,0,6,8,7,9,0,4,0,5] [10] [] t80385 = true := by
  decide +kernel
def t80384 : CertTree := (.conflictDup 4 6 9 11)
theorem t80384_ok : checkTreeNode 12 85 11 [1,2,0,6,7,8,9,0,4,10,5] [] [] t80384 = true := by
  decide +kernel
def t80383 : CertTree := (.dual 9998 [(357,p 0x172d4916a40b51c5a8c34618830c2),(476,p 0x5cb5245a9034618830c2),(3572,p 0x5294)] [])
theorem t80383_ok : checkTreeNode 12 85 11 [1,2,0,6,7,8,9,10,4,0,5] [] [] t80383 = true := by
  decide +kernel
def t80382 : CertTree := (.conflictDup 0 3 3 5)
theorem t80382_ok : checkTreeNode 12 85 11 [1,2,10,6,7,8,9,0,4,0,5] [] [] t80382 = true := by
  decide +kernel
def t80381 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t80381_ok : checkTreeNode 12 85 11 [1,2,0,6,7,8,9,0,4,0,5] [10] [] t80381 = true := by
  decide +kernel
def t44617 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t44617_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,8,9,4,7,5] [] [] t44617 = true := by
  decide +kernel
def t44616 : CertTree := (.branch false t80437 [(2,t80438),(4,t80439),(7,t80440)])
theorem t44616_ok : checkTreeNode 12 85 10 [1,2,0,6,0,9,8,0,4,7,5] [] [] t44616 = true := by
  dsimp only [t44616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80437_ok,t80438_ok,t80439_ok,t80440_ok]
  decide +kernel
def t44615 : CertTree := (.branch false t80433 [(2,t80434),(5,t80435),(7,t80436)])
theorem t44615_ok : checkTreeNode 12 85 10 [1,2,0,6,9,0,8,0,4,7,5] [] [] t44615 = true := by
  dsimp only [t44615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80433_ok,t80434_ok,t80435_ok,t80436_ok]
  decide +kernel
def t44614 : CertTree := (.conflictDup 0 3 9 11)
theorem t44614_ok : checkTreeNode 12 85 10 [1,2,9,6,0,0,8,0,4,7,5] [] [] t44614 = true := by
  decide +kernel
def t44613 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t44613_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,8,0,4,7,5] [9] [] t44613 = true := by
  decide +kernel
def t44612 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t44612_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,0,9,4,7,5] [] [] t44612 = true := by
  decide +kernel
def t44611 : CertTree := (.branch false t80429 [(2,t80430),(4,t80431),(7,t80432)])
theorem t44611_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,9,0,4,7,5] [] [] t44611 = true := by
  dsimp only [t44611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80429_ok,t80430_ok,t80431_ok,t80432_ok]
  decide +kernel
def t44610 : CertTree := (.branch false t80425 [(2,t80426),(6,t80427),(7,t80428)])
theorem t44610_ok : checkTreeNode 12 85 10 [1,2,0,6,9,8,0,0,4,7,5] [] [] t44610 = true := by
  dsimp only [t44610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80425_ok,t80426_ok,t80427_ok,t80428_ok]
  decide +kernel
def t44609 : CertTree := (.conflictDup 0 3 9 11)
theorem t44609_ok : checkTreeNode 12 85 10 [1,2,9,6,0,8,0,0,4,7,5] [] [] t44609 = true := by
  decide +kernel
def t44608 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t44608_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,0,0,4,7,5] [9] [] t44608 = true := by
  decide +kernel
def t44607 : CertTree := (.dual 10002 [(1667,p 0x133c6314318824418820c2),(3333,p 0x1e318c)] [])
theorem t44607_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,0,9,4,7,5] [] [] t44607 = true := by
  decide +kernel
def t44606 : CertTree := (.branch false t80421 [(2,t80422),(5,t80423),(7,t80424)])
theorem t44606_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,9,0,4,7,5] [] [] t44606 = true := by
  dsimp only [t44606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80421_ok,t80422_ok,t80423_ok,t80424_ok]
  decide +kernel
def t44605 : CertTree := (.branch false t80417 [(2,t80418),(6,t80419),(7,t80420)])
theorem t44605_ok : checkTreeNode 12 85 10 [1,2,0,6,8,9,0,0,4,7,5] [] [] t44605 = true := by
  dsimp only [t44605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80417_ok,t80418_ok,t80419_ok,t80420_ok]
  decide +kernel
def t44604 : CertTree := (.conflictDup 0 3 9 11)
theorem t44604_ok : checkTreeNode 12 85 10 [1,2,9,6,8,0,0,0,4,7,5] [] [] t44604 = true := by
  decide +kernel
def t44603 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t44603_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,0,0,4,7,5] [9] [] t44603 = true := by
  decide +kernel
def t44602 : CertTree := (.conflictDup 7 9 9 11)
theorem t44602_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,7,9,4,8,5] [] [] t44602 = true := by
  decide +kernel
def t44601 : CertTree := (.branch false t80413 [(2,t80414),(4,t80415),(7,t80416)])
theorem t44601_ok : checkTreeNode 12 85 10 [1,2,0,6,0,9,7,0,4,8,5] [] [] t44601 = true := by
  dsimp only [t44601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80413_ok,t80414_ok,t80415_ok,t80416_ok]
  decide +kernel
def t44600 : CertTree := (.branch false t80409 [(2,t80410),(5,t80411),(7,t80412)])
theorem t44600_ok : checkTreeNode 12 85 10 [1,2,0,6,9,0,7,0,4,8,5] [] [] t44600 = true := by
  dsimp only [t44600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80409_ok,t80410_ok,t80411_ok,t80412_ok]
  decide +kernel
def t44599 : CertTree := (.conflictDup 1 4 8 11)
theorem t44599_ok : checkTreeNode 12 85 10 [1,2,9,6,0,0,7,0,4,8,5] [] [] t44599 = true := by
  decide +kernel
def t44598 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t44598_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,7,0,4,8,5] [9] [] t44598 = true := by
  decide +kernel
def t44597 : CertTree := (.branch false t80405 [(2,t80406),(4,t80407),(7,t80408)])
theorem t44597_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,7,0,4,9,5] [] [] t44597 = true := by
  dsimp only [t44597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80405_ok,t80406_ok,t80407_ok,t80408_ok]
  decide +kernel
def t44596 : CertTree := (.dual 10002 [(294,p 0xb96a48b5205a8e2d4626414834618830c2),(882,p 0x2e5a922d481e314824418820c2),(295,p 0x2e5a922d481a314824318818c2)] [])
theorem t44596_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,7,9,4,0,5] [] [] t44596 = true := by
  decide +kernel
def t44595 : CertTree := (.conflictDup 3 5 5 7)
theorem t44595_ok : checkTreeNode 12 85 10 [1,2,0,6,9,8,7,0,4,0,5] [] [] t44595 = true := by
  decide +kernel
def t44594 : CertTree := (.conflictDup 2 4 5 7)
theorem t44594_ok : checkTreeNode 12 85 10 [1,2,9,6,0,8,7,0,4,0,5] [] [] t44594 = true := by
  decide +kernel
def t44593 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t44593_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,7,0,4,0,5] [9] [] t44593 = true := by
  decide +kernel
def t44592 : CertTree := (.conflictDup 3 5 9 11)
theorem t44592_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,7,0,4,9,5] [] [] t44592 = true := by
  decide +kernel
def t44591 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t44591_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,7,9,4,0,5] [] [] t44591 = true := by
  decide +kernel
def t44590 : CertTree := (.dual 9 [(1,p 0x2e5a925ca41c4a0c2c518828c2)] [])
theorem t44590_ok : checkTreeNode 12 85 10 [1,2,0,6,8,9,7,0,4,0,5] [] [] t44590 = true := by
  decide +kernel
def t44589 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t44589_ok : checkTreeNode 12 85 10 [1,2,9,6,8,0,7,0,4,0,5] [] [] t44589 = true := by
  decide +kernel
def t44588 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t44588_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,7,0,4,0,5] [9] [] t44588 = true := by
  decide +kernel
def t44587 : CertTree := (.conflictDup 7 9 9 11)
theorem t44587_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,0,9,4,8,5] [] [] t44587 = true := by
  decide +kernel
def t44586 : CertTree := (.branch false t80401 [(2,t80402),(4,t80403),(7,t80404)])
theorem t44586_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,9,0,4,8,5] [] [] t44586 = true := by
  dsimp only [t44586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80401_ok,t80402_ok,t80403_ok,t80404_ok]
  decide +kernel
def t44585 : CertTree := (.branch false t80397 [(2,t80398),(6,t80399),(7,t80400)])
theorem t44585_ok : checkTreeNode 12 85 10 [1,2,0,6,9,7,0,0,4,8,5] [] [] t44585 = true := by
  dsimp only [t44585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80397_ok,t80398_ok,t80399_ok,t80400_ok]
  decide +kernel
def t44584 : CertTree := (.conflictDup 1 4 8 11)
theorem t44584_ok : checkTreeNode 12 85 10 [1,2,9,6,0,7,0,0,4,8,5] [] [] t44584 = true := by
  decide +kernel
def t44583 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t44583_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,0,0,4,8,5] [9] [] t44583 = true := by
  decide +kernel
def t44582 : CertTree := (.branch false t80393 [(2,t80394),(4,t80395),(7,t80396)])
theorem t44582_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,8,0,4,9,5] [] [] t44582 = true := by
  dsimp only [t44582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80393_ok,t80394_ok,t80395_ok,t80396_ok]
  decide +kernel
def t44581 : CertTree := (.dual 10002 [(294,p 0xb96a48b5205a8e2d4626414834618830c2),(882,p 0x2e5a922d481e314824418820c2),(295,p 0x2e5a922d481a314824318818c2)] [])
theorem t44581_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,8,9,4,0,5] [] [] t44581 = true := by
  decide +kernel
def t44580 : CertTree := (.conflictDup 3 5 5 7)
theorem t44580_ok : checkTreeNode 12 85 10 [1,2,0,6,9,7,8,0,4,0,5] [] [] t44580 = true := by
  decide +kernel
def t44579 : CertTree := (.conflictDup 2 4 5 7)
theorem t44579_ok : checkTreeNode 12 85 10 [1,2,9,6,0,7,8,0,4,0,5] [] [] t44579 = true := by
  decide +kernel
def t44578 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t44578_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,8,0,4,0,5] [9] [] t44578 = true := by
  decide +kernel
def t44577 : CertTree := (.conflictDup 3 5 9 11)
theorem t44577_ok : checkTreeNode 12 85 10 [1,2,0,6,8,7,0,0,4,9,5] [] [] t44577 = true := by
  decide +kernel
def t44576 : CertTree := (.branch false t80389 [(2,t80390),(6,t80391),(9,t80392)])
theorem t44576_ok : checkTreeNode 12 85 10 [1,2,0,6,8,7,0,9,4,0,5] [] [] t44576 = true := by
  dsimp only [t44576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80389_ok,t80390_ok,t80391_ok,t80392_ok]
  decide +kernel
def t44575 : CertTree := (.branch false t80385 [(2,t80386),(7,t80387),(9,t80388)])
theorem t44575_ok : checkTreeNode 12 85 10 [1,2,0,6,8,7,9,0,4,0,5] [] [] t44575 = true := by
  dsimp only [t44575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80385_ok,t80386_ok,t80387_ok,t80388_ok]
  decide +kernel
def t44574 : CertTree := (.conflictDup 2 4 4 6)
theorem t44574_ok : checkTreeNode 12 85 10 [1,2,9,6,8,7,0,0,4,0,5] [] [] t44574 = true := by
  decide +kernel
def t44573 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t44573_ok : checkTreeNode 12 85 10 [1,2,0,6,8,7,0,0,4,0,5] [9] [] t44573 = true := by
  decide +kernel
def t44572 : CertTree := (.conflictDup 3 5 8 10)
theorem t44572_ok : checkTreeNode 12 85 10 [1,2,0,6,7,0,0,8,4,9,5] [] [] t44572 = true := by
  decide +kernel
def t44571 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t44571_ok : checkTreeNode 12 85 10 [1,2,0,6,7,0,9,8,4,0,5] [] [] t44571 = true := by
  decide +kernel
def t44570 : CertTree := (.dual 16 [(1,p 0xb96a48b520a92730839439c82c518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2)] [])
theorem t44570_ok : checkTreeNode 12 85 10 [1,2,0,6,7,9,0,8,4,0,5] [] [] t44570 = true := by
  decide +kernel
def t44569 : CertTree := (.conflictDup 0 3 7 9)
theorem t44569_ok : checkTreeNode 12 85 10 [1,2,9,6,7,0,0,8,4,0,5] [] [] t44569 = true := by
  decide +kernel
def t44568 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t44568_ok : checkTreeNode 12 85 10 [1,2,0,6,7,0,0,8,4,0,5] [9] [] t44568 = true := by
  decide +kernel
def t44567 : CertTree := (.conflictDup 3 5 8 10)
theorem t44567_ok : checkTreeNode 12 85 10 [1,2,0,6,7,0,8,0,4,9,5] [] [] t44567 = true := by
  decide +kernel
def t44566 : CertTree := (.conflictDup 3 5 7 9)
theorem t44566_ok : checkTreeNode 12 85 10 [1,2,0,6,7,0,8,9,4,0,5] [] [] t44566 = true := by
  decide +kernel
def t44565 : CertTree := (.dual 9 [(1,p 0x2e5a925ca41c4a0c2c518828c2)] [])
theorem t44565_ok : checkTreeNode 12 85 10 [1,2,0,6,7,9,8,0,4,0,5] [] [] t44565 = true := by
  decide +kernel
def t44564 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t44564_ok : checkTreeNode 12 85 10 [1,2,9,6,7,0,8,0,4,0,5] [] [] t44564 = true := by
  decide +kernel
def t44563 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t44563_ok : checkTreeNode 12 85 10 [1,2,0,6,7,0,8,0,4,0,5] [9] [] t44563 = true := by
  decide +kernel
def t44562 : CertTree := (.conflictDup 3 5 8 10)
theorem t44562_ok : checkTreeNode 12 85 10 [1,2,0,6,7,8,0,0,4,9,5] [] [] t44562 = true := by
  decide +kernel
def t44561 : CertTree := (.conflictDup 3 5 7 9)
theorem t44561_ok : checkTreeNode 12 85 10 [1,2,0,6,7,8,0,9,4,0,5] [] [] t44561 = true := by
  decide +kernel
def t44560 : CertTree := (.branch false t80381 [(2,t80382),(7,t80383),(9,t80384)])
theorem t44560_ok : checkTreeNode 12 85 10 [1,2,0,6,7,8,9,0,4,0,5] [] [] t44560 = true := by
  dsimp only [t44560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80381_ok,t80382_ok,t80383_ok,t80384_ok]
  decide +kernel
def t44559 : CertTree := (.conflictDup 2 4 4 6)
theorem t44559_ok : checkTreeNode 12 85 10 [1,2,9,6,7,8,0,0,4,0,5] [] [] t44559 = true := by
  decide +kernel
def t44558 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t44558_ok : checkTreeNode 12 85 10 [1,2,0,6,7,8,0,0,4,0,5] [9] [] t44558 = true := by
  decide +kernel
def t22646 : CertTree := (.conflictDup 7 9 9 11)
theorem t22646_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,0,8,4,7,5] [] [] t22646 = true := by
  decide +kernel
def t22645 : CertTree := (.branch false t44613 [(2,t44614),(4,t44615),(5,t44616),(7,t44617)])
theorem t22645_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,8,0,4,7,5] [] [] t22645 = true := by
  dsimp only [t22645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44613_ok,t44614_ok,t44615_ok,t44616_ok,t44617_ok]
  decide +kernel
def t22644 : CertTree := (.branch false t44608 [(2,t44609),(4,t44610),(6,t44611),(7,t44612)])
theorem t22644_ok : checkTreeNode 12 85 9 [1,2,0,6,0,8,0,0,4,7,5] [] [] t22644 = true := by
  dsimp only [t22644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44608_ok,t44609_ok,t44610_ok,t44611_ok,t44612_ok]
  decide +kernel
def t22643 : CertTree := (.branch false t44603 [(2,t44604),(5,t44605),(6,t44606),(7,t44607)])
theorem t22643_ok : checkTreeNode 12 85 9 [1,2,0,6,8,0,0,0,4,7,5] [] [] t22643 = true := by
  dsimp only [t22643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44603_ok,t44604_ok,t44605_ok,t44606_ok,t44607_ok]
  decide +kernel
def t22642 : CertTree := (.conflictDup 1 4 8 11)
theorem t22642_ok : checkTreeNode 12 85 9 [1,2,8,6,0,0,0,0,4,7,5] [] [] t22642 = true := by
  decide +kernel
def t22641 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t22641_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,0,0,4,7,5] [8] [] t22641 = true := by
  decide +kernel
def t22640 : CertTree := (.branch false t44598 [(2,t44599),(4,t44600),(5,t44601),(7,t44602)])
theorem t22640_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,7,0,4,8,5] [] [] t22640 = true := by
  dsimp only [t22640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44598_ok,t44599_ok,t44600_ok,t44601_ok,t44602_ok]
  decide +kernel
def t22639 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e314824418820c2)] [])
theorem t22639_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,7,8,4,0,5] [] [] t22639 = true := by
  decide +kernel
def t22638 : CertTree := (.branch false t44593 [(2,t44594),(4,t44595),(7,t44596),(9,t44597)])
theorem t22638_ok : checkTreeNode 12 85 9 [1,2,0,6,0,8,7,0,4,0,5] [] [] t22638 = true := by
  dsimp only [t22638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44593_ok,t44594_ok,t44595_ok,t44596_ok,t44597_ok]
  decide +kernel
def t22637 : CertTree := (.branch false t44588 [(2,t44589),(5,t44590),(7,t44591),(9,t44592)])
theorem t22637_ok : checkTreeNode 12 85 9 [1,2,0,6,8,0,7,0,4,0,5] [] [] t22637 = true := by
  dsimp only [t22637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44588_ok,t44589_ok,t44590_ok,t44591_ok,t44592_ok]
  decide +kernel
def t22636 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t22636_ok : checkTreeNode 12 85 9 [1,2,8,6,0,0,7,0,4,0,5] [] [] t22636 = true := by
  decide +kernel
def t22635 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t22635_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,7,0,4,0,5] [8] [] t22635 = true := by
  decide +kernel
def t22634 : CertTree := (.branch false t44583 [(2,t44584),(4,t44585),(6,t44586),(7,t44587)])
theorem t22634_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,0,0,4,8,5] [] [] t22634 = true := by
  dsimp only [t22634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44583_ok,t44584_ok,t44585_ok,t44586_ok,t44587_ok]
  decide +kernel
def t22633 : CertTree := (.dual 4999 [(52,p 0x172d4916a41728e626414834618830c2),(52,p 0x172d4916a41524e622394834618830c2),(625,p 0x172d4916a41320e61e314824418820c2),(417,p 0xa528294a)] [])
theorem t22633_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,0,8,4,0,5] [] [] t22633 = true := by
  decide +kernel
def t22632 : CertTree := (.branch false t44578 [(2,t44579),(4,t44580),(7,t44581),(9,t44582)])
theorem t22632_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,8,0,4,0,5] [] [] t22632 = true := by
  dsimp only [t22632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44578_ok,t44579_ok,t44580_ok,t44581_ok,t44582_ok]
  decide +kernel
def t22631 : CertTree := (.branch false t44573 [(2,t44574),(6,t44575),(7,t44576),(9,t44577)])
theorem t22631_ok : checkTreeNode 12 85 9 [1,2,0,6,8,7,0,0,4,0,5] [] [] t22631 = true := by
  dsimp only [t22631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44573_ok,t44574_ok,t44575_ok,t44576_ok,t44577_ok]
  decide +kernel
def t22630 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t22630_ok : checkTreeNode 12 85 9 [1,2,8,6,0,7,0,0,4,0,5] [] [] t22630 = true := by
  decide +kernel
def t22629 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t22629_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,0,0,4,0,5] [8] [] t22629 = true := by
  decide +kernel
def t22628 : CertTree := (.conflictDup 3 5 9 11)
theorem t22628_ok : checkTreeNode 12 85 9 [1,2,0,6,7,0,0,0,4,8,5] [] [] t22628 = true := by
  decide +kernel
def t22627 : CertTree := (.branch false t44568 [(2,t44569),(5,t44570),(6,t44571),(9,t44572)])
theorem t22627_ok : checkTreeNode 12 85 9 [1,2,0,6,7,0,0,8,4,0,5] [] [] t22627 = true := by
  dsimp only [t22627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44568_ok,t44569_ok,t44570_ok,t44571_ok,t44572_ok]
  decide +kernel
def t22626 : CertTree := (.branch false t44563 [(2,t44564),(5,t44565),(7,t44566),(9,t44567)])
theorem t22626_ok : checkTreeNode 12 85 9 [1,2,0,6,7,0,8,0,4,0,5] [] [] t22626 = true := by
  dsimp only [t22626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44563_ok,t44564_ok,t44565_ok,t44566_ok,t44567_ok]
  decide +kernel
def t22625 : CertTree := (.branch false t44558 [(2,t44559),(6,t44560),(7,t44561),(9,t44562)])
theorem t22625_ok : checkTreeNode 12 85 9 [1,2,0,6,7,8,0,0,4,0,5] [] [] t22625 = true := by
  dsimp only [t22625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44558_ok,t44559_ok,t44560_ok,t44561_ok,t44562_ok]
  decide +kernel
def t22624 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t22624_ok : checkTreeNode 12 85 9 [1,2,8,6,7,0,0,0,4,0,5] [] [] t22624 = true := by
  decide +kernel
def t22623 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t22623_ok : checkTreeNode 12 85 9 [1,2,0,6,7,0,0,0,4,0,5] [8] [] t22623 = true := by
  decide +kernel
def t10958 : CertTree := (.branch false t22641 [(2,t22642),(4,t22643),(5,t22644),(6,t22645),(7,t22646)])
theorem t10958_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,0,0,4,7,5] [] [] t10958 = true := by
  dsimp only [t10958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22641_ok,t22642_ok,t22643_ok,t22644_ok,t22645_ok,t22646_ok]
  decide +kernel
def t10957 : CertTree := (.dual 10000 [(333,p 0x2e5a922d482e9a239482c518828c2),(334,p 0x2e5a922d482a99e39482c518828c2),(666,p 0x2e5a922d482689a314824418820c2),(1000,p 0x294a1a294a)] [])
theorem t10957_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,0,7,4,0,5] [] [] t10957 = true := by
  decide +kernel
def t10956 : CertTree := (.branch false t22635 [(2,t22636),(4,t22637),(5,t22638),(7,t22639),(9,t22640)])
theorem t10956_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,7,0,4,0,5] [] [] t10956 = true := by
  dsimp only [t10956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22635_ok,t22636_ok,t22637_ok,t22638_ok,t22639_ok,t22640_ok]
  decide +kernel
def t10955 : CertTree := (.branch false t22629 [(2,t22630),(4,t22631),(6,t22632),(7,t22633),(9,t22634)])
theorem t10955_ok : checkTreeNode 12 85 8 [1,2,0,6,0,7,0,0,4,0,5] [] [] t10955 = true := by
  dsimp only [t10955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22629_ok,t22630_ok,t22631_ok,t22632_ok,t22633_ok,t22634_ok]
  decide +kernel
def t10954 : CertTree := (.branch false t22623 [(2,t22624),(5,t22625),(6,t22626),(7,t22627),(9,t22628)])
theorem t10954_ok : checkTreeNode 12 85 8 [1,2,0,6,7,0,0,0,4,0,5] [] [] t10954 = true := by
  dsimp only [t10954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22623_ok,t22624_ok,t22625_ok,t22626_ok,t22627_ok,t22628_ok]
  decide +kernel
def t10953 : CertTree := (.dual 48 [(2,p 0x2e5a925d74d11ca40c51852882942),(1,p 0xb96a4974d13c62902946),(2,p 0x5cb524ba289e3148),(3,p 0x5cb5248a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t10953_ok : checkTreeNode 12 85 8 [1,2,7,6,0,0,0,0,4,0,5] [] [] t10953 = true := by
  decide +kernel
def t10952 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t10952_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,0,0,4,0,5] [7] [] t10952 = true := by
  decide +kernel
def t4486 : CertTree := (.branch false t10952 [(2,t10953),(4,t10954),(5,t10955),(6,t10956),(7,t10957),(9,t10958)])
theorem t4486_ok : checkTreeNode 12 85 7 [1,2,0,6,0,0,0,0,4,0,5] [] [] t4486 = true := by
  dsimp only [t4486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10952_ok,t10953_ok,t10954_ok,t10955_ok,t10956_ok,t10957_ok,t10958_ok]
  decide +kernel
end Pure12L85
