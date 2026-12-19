import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225984 : CertTree := (.conflictDup 1 4 6 9)
theorem t225984_ok : checkTreeNode 11 72 16 [1,4,15,2,8,9,3,11,7,6] [] [] t225984 = true := by
  decide +kernel
def t225983 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225983_ok : checkTreeNode 11 72 16 [1,4,0,2,8,9,3,11,7,6] [15] [] t225983 = true := by
  decide +kernel
def t220603 : CertTree := (.branch false t225983 [(2,t225984)])
theorem t220603_ok : checkTreeNode 11 72 15 [1,4,0,2,8,9,3,11,7,6] [] [] t220603 = true := by
  dsimp only [t220603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225983_ok,t225984_ok]
  decide +kernel
def t208358 : CertTree := (.conflictDup 4 7 7 10)
theorem t208358_ok : checkTreeNode 11 72 14 [1,9,0,2,4,13,3,8,7,5] [] [] t208358 = true := by
  decide +kernel
def t208357 : CertTree := (.conflictDup 2 4 7 9)
theorem t208357_ok : checkTreeNode 11 72 14 [1,9,13,2,4,0,3,8,7,5] [] [] t208357 = true := by
  decide +kernel
def t208356 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t208356_ok : checkTreeNode 11 72 14 [1,9,0,2,4,0,3,8,7,5] [13] [] t208356 = true := by
  decide +kernel
def t208355 : CertTree := (.advance 6 8 t220603)
theorem t208355_ok : checkTreeNode 11 72 14 [1,4,0,2,8,9,3,11,7,6] [] [] t208355 = true := by
  dsimp only [t208355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220603_ok]
  decide +kernel
def t208354 : CertTree := (.conflictDup 0 4 7 9)
theorem t208354_ok : checkTreeNode 11 72 14 [1,4,13,2,9,7,3,12,8,6] [] [] t208354 = true := by
  decide +kernel
def t208353 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t208353_ok : checkTreeNode 11 72 14 [1,4,0,2,9,7,3,12,8,6] [13] [] t208353 = true := by
  decide +kernel
def t185230 : CertTree := (.branch false t208356 [(2,t208357),(5,t208358)])
theorem t185230_ok : checkTreeNode 11 72 13 [1,9,0,2,4,0,3,8,7,5] [] [] t185230 = true := by
  dsimp only [t185230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208356_ok,t208357_ok,t208358_ok]
  decide +kernel
def t185229 : CertTree := (.advance 8 10 t208355)
theorem t185229_ok : checkTreeNode 11 72 13 [1,4,0,2,8,9,3,11,7,6] [] [] t185229 = true := by
  dsimp only [t185229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208355_ok]
  decide +kernel
def t185228 : CertTree := (.conflictDup 4 6 7 10)
theorem t185228_ok : checkTreeNode 11 72 13 [1,4,0,2,9,12,3,7,8,6] [] [] t185228 = true := by
  decide +kernel
def t185227 : CertTree := (.conflictDup 2 4 8 10)
theorem t185227_ok : checkTreeNode 11 72 13 [1,4,12,2,9,0,3,7,8,6] [] [] t185227 = true := by
  decide +kernel
def t185226 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t185226_ok : checkTreeNode 11 72 13 [1,4,0,2,9,0,3,7,8,6] [12] [] t185226 = true := by
  decide +kernel
def t185225 : CertTree := (.branch false t208353 [(2,t208354)])
theorem t185225_ok : checkTreeNode 11 72 13 [1,4,0,2,9,7,3,12,8,6] [] [] t185225 = true := by
  dsimp only [t185225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208353_ok,t208354_ok]
  decide +kernel
def t185224 : CertTree := (.conflictDup 2 4 8 10)
theorem t185224_ok : checkTreeNode 11 72 13 [1,4,12,2,9,7,3,0,8,6] [] [] t185224 = true := by
  decide +kernel
def t185223 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t185223_ok : checkTreeNode 11 72 13 [1,4,0,2,9,7,3,0,8,6] [12] [] t185223 = true := by
  decide +kernel
def t153429 : CertTree := (.advance 8 10 t185230)
theorem t153429_ok : checkTreeNode 11 72 12 [1,9,0,2,4,0,3,8,7,5] [] [] t153429 = true := by
  dsimp only [t153429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185230_ok]
  decide +kernel
def t153428 : CertTree := (.conflictDup 3 6 7 9)
theorem t153428_ok : checkTreeNode 11 72 12 [1,8,0,2,4,11,3,10,7,5] [] [] t153428 = true := by
  decide +kernel
def t153427 : CertTree := (.conflictDup 0 4 7 10)
theorem t153427_ok : checkTreeNode 11 72 12 [1,8,11,2,4,0,3,10,7,5] [] [] t153427 = true := by
  decide +kernel
def t153426 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153426_ok : checkTreeNode 11 72 12 [1,8,0,2,4,0,3,10,7,5] [11] [] t153426 = true := by
  decide +kernel
def t153425 : CertTree := (.conflictDup 4 7 7 10)
theorem t153425_ok : checkTreeNode 11 72 12 [1,4,0,2,8,11,3,9,7,6] [] [] t153425 = true := by
  decide +kernel
def t153424 : CertTree := (.conflictDup 2 4 8 10)
theorem t153424_ok : checkTreeNode 11 72 12 [1,4,11,2,8,0,3,9,7,6] [] [] t153424 = true := by
  decide +kernel
def t153423 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153423_ok : checkTreeNode 11 72 12 [1,4,0,2,8,0,3,9,7,6] [11] [] t153423 = true := by
  decide +kernel
def t153422 : CertTree := (.advance 5 7 t185229)
theorem t153422_ok : checkTreeNode 11 72 12 [1,4,0,2,8,9,3,11,7,6] [] [] t153422 = true := by
  dsimp only [t153422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185229_ok]
  decide +kernel
def t153421 : CertTree := (.conflictDup 2 4 8 10)
theorem t153421_ok : checkTreeNode 11 72 12 [1,4,11,2,8,9,3,0,7,6] [] [] t153421 = true := by
  decide +kernel
def t153420 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t153420_ok : checkTreeNode 11 72 12 [1,4,0,2,8,9,3,0,7,6] [11] [] t153420 = true := by
  decide +kernel
def t153419 : CertTree := (.branch false t185226 [(2,t185227),(5,t185228)])
theorem t153419_ok : checkTreeNode 11 72 12 [1,4,0,2,9,0,3,7,8,6] [] [] t153419 = true := by
  dsimp only [t153419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185226_ok,t185227_ok,t185228_ok]
  decide +kernel
def t153418 : CertTree := (.branch false t185223 [(2,t185224),(7,t185225)])
theorem t153418_ok : checkTreeNode 11 72 12 [1,4,0,2,9,7,3,0,8,6] [] [] t153418 = true := by
  dsimp only [t153418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185223_ok,t185224_ok,t185225_ok]
  decide +kernel
def t153417 : CertTree := (.conflictDup 5 7 8 10)
theorem t153417_ok : checkTreeNode 11 72 12 [1,4,0,2,7,11,3,10,8,6] [] [] t153417 = true := by
  decide +kernel
def t153416 : CertTree := (.conflictDup 1 5 7 10)
theorem t153416_ok : checkTreeNode 11 72 12 [1,4,11,2,7,0,3,10,8,6] [] [] t153416 = true := by
  decide +kernel
def t153415 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153415_ok : checkTreeNode 11 72 12 [1,4,0,2,7,0,3,10,8,6] [11] [] t153415 = true := by
  decide +kernel
def t153414 : CertTree := (.conflictDup 6 8 8 10)
theorem t153414_ok : checkTreeNode 11 72 12 [1,4,0,2,7,10,3,11,8,6] [] [] t153414 = true := by
  decide +kernel
def t153413 : CertTree := (.conflictDup 2 4 5 7)
theorem t153413_ok : checkTreeNode 11 72 12 [1,4,11,2,7,10,3,0,8,6] [] [] t153413 = true := by
  decide +kernel
def t153412 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t153412_ok : checkTreeNode 11 72 12 [1,4,0,2,7,10,3,0,8,6] [11] [] t153412 = true := by
  decide +kernel
def t153411 : CertTree := (.conflictDup 4 7 7 10)
theorem t153411_ok : checkTreeNode 11 72 12 [1,4,0,2,8,11,3,9,6,7] [] [] t153411 = true := by
  decide +kernel
def t153410 : CertTree := (.conflictDup 2 4 8 10)
theorem t153410_ok : checkTreeNode 11 72 12 [1,4,11,2,8,0,3,9,6,7] [] [] t153410 = true := by
  decide +kernel
def t153409 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153409_ok : checkTreeNode 11 72 12 [1,4,0,2,8,0,3,9,6,7] [11] [] t153409 = true := by
  decide +kernel
def t153408 : CertTree := (.conflictDup 4 6 7 9)
theorem t153408_ok : checkTreeNode 11 72 12 [1,4,0,2,8,9,3,11,6,7] [] [] t153408 = true := by
  decide +kernel
def t153407 : CertTree := (.conflictDup 2 4 8 10)
theorem t153407_ok : checkTreeNode 11 72 12 [1,4,11,2,8,9,3,0,6,7] [] [] t153407 = true := by
  decide +kernel
def t153406 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t153406_ok : checkTreeNode 11 72 12 [1,4,0,2,8,9,3,0,6,7] [11] [] t153406 = true := by
  decide +kernel
def t153405 : CertTree := (.conflictDup 4 6 7 10)
theorem t153405_ok : checkTreeNode 11 72 12 [1,4,0,2,10,11,3,6,8,7] [] [] t153405 = true := by
  decide +kernel
def t153404 : CertTree := (.conflictDup 1 3 8 10)
theorem t153404_ok : checkTreeNode 11 72 12 [1,4,11,2,10,0,3,6,8,7] [] [] t153404 = true := by
  decide +kernel
def t153403 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153403_ok : checkTreeNode 11 72 12 [1,4,0,2,10,0,3,6,8,7] [11] [] t153403 = true := by
  decide +kernel
def t115593 : CertTree := (.advance 6 8 t153429)
theorem t115593_ok : checkTreeNode 11 72 11 [1,9,0,2,4,0,3,8,7,5] [] [] t115593 = true := by
  dsimp only [t115593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153429_ok]
  decide +kernel
def t115592 : CertTree := (.branch false t153426 [(2,t153427),(5,t153428)])
theorem t115592_ok : checkTreeNode 11 72 11 [1,8,0,2,4,0,3,10,7,5] [] [] t115592 = true := by
  dsimp only [t115592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153426_ok,t153427_ok,t153428_ok]
  decide +kernel
def t115591 : CertTree := (.dual 13 [(1,p 0x1529071483094144a083c618830c2)] [])
theorem t115591_ok : checkTreeNode 11 72 11 [1,8,0,2,4,10,3,0,7,5] [] [] t115591 = true := by
  decide +kernel
def t115590 : CertTree := (.conflictDup 2 4 8 10)
theorem t115590_ok : checkTreeNode 11 72 11 [1,8,10,2,4,0,3,0,7,5] [] [] t115590 = true := by
  decide +kernel
def t115589 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t115589_ok : checkTreeNode 11 72 11 [1,8,0,2,4,0,3,0,7,5] [10] [] t115589 = true := by
  decide +kernel
def t115588 : CertTree := (.branch false t153423 [(2,t153424),(5,t153425)])
theorem t115588_ok : checkTreeNode 11 72 11 [1,4,0,2,8,0,3,9,7,6] [] [] t115588 = true := by
  dsimp only [t115588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153423_ok,t153424_ok,t153425_ok]
  decide +kernel
def t115587 : CertTree := (.branch false t153420 [(2,t153421),(7,t153422)])
theorem t115587_ok : checkTreeNode 11 72 11 [1,4,0,2,8,9,3,0,7,6] [] [] t115587 = true := by
  dsimp only [t115587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153420_ok,t153421_ok,t153422_ok]
  decide +kernel
def t115586 : CertTree := (.advance 3 5 t153419)
theorem t115586_ok : checkTreeNode 11 72 11 [1,4,0,2,9,0,3,7,8,6] [] [] t115586 = true := by
  dsimp only [t115586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153419_ok]
  decide +kernel
def t115585 : CertTree := (.advance 3 5 t153418)
theorem t115585_ok : checkTreeNode 11 72 11 [1,4,0,2,9,7,3,0,8,6] [] [] t115585 = true := by
  dsimp only [t115585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153418_ok]
  decide +kernel
def t115584 : CertTree := (.branch false t153415 [(2,t153416),(5,t153417)])
theorem t115584_ok : checkTreeNode 11 72 11 [1,4,0,2,7,0,3,10,8,6] [] [] t115584 = true := by
  dsimp only [t115584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153415_ok,t153416_ok,t153417_ok]
  decide +kernel
def t115583 : CertTree := (.branch false t153412 [(2,t153413),(7,t153414)])
theorem t115583_ok : checkTreeNode 11 72 11 [1,4,0,2,7,10,3,0,8,6] [] [] t115583 = true := by
  dsimp only [t115583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153412_ok,t153413_ok,t153414_ok]
  decide +kernel
def t115582 : CertTree := (.conflictDup 1 3 8 10)
theorem t115582_ok : checkTreeNode 11 72 11 [1,4,10,2,7,0,3,0,8,6] [] [] t115582 = true := by
  decide +kernel
def t115581 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t115581_ok : checkTreeNode 11 72 11 [1,4,0,2,7,0,3,0,8,6] [10] [] t115581 = true := by
  decide +kernel
def t115580 : CertTree := (.branch false t153409 [(2,t153410),(5,t153411)])
theorem t115580_ok : checkTreeNode 11 72 11 [1,4,0,2,8,0,3,9,6,7] [] [] t115580 = true := by
  dsimp only [t115580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153409_ok,t153410_ok,t153411_ok]
  decide +kernel
def t115579 : CertTree := (.branch false t153406 [(2,t153407),(7,t153408)])
theorem t115579_ok : checkTreeNode 11 72 11 [1,4,0,2,8,9,3,0,6,7] [] [] t115579 = true := by
  dsimp only [t115579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153406_ok,t153407_ok,t153408_ok]
  decide +kernel
def t115578 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t115578_ok : checkTreeNode 11 72 11 [1,4,0,2,0,10,3,6,8,7] [] [] t115578 = true := by
  decide +kernel
def t115577 : CertTree := (.branch false t153403 [(2,t153404),(5,t153405)])
theorem t115577_ok : checkTreeNode 11 72 11 [1,4,0,2,10,0,3,6,8,7] [] [] t115577 = true := by
  dsimp only [t115577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153403_ok,t153404_ok,t153405_ok]
  decide +kernel
def t115576 : CertTree := (.conflictDup 0 3 8 10)
theorem t115576_ok : checkTreeNode 11 72 11 [1,4,10,2,0,0,3,6,8,7] [] [] t115576 = true := by
  decide +kernel
def t115575 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t115575_ok : checkTreeNode 11 72 11 [1,4,0,2,0,0,3,6,8,7] [10] [] t115575 = true := by
  decide +kernel
def t115574 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t115574_ok : checkTreeNode 11 72 11 [1,4,0,2,0,6,3,10,8,7] [] [] t115574 = true := by
  decide +kernel
def t115573 : CertTree := (.dual 13 [(1,p 0x1529071483094144a083c618830c2)] [])
theorem t115573_ok : checkTreeNode 11 72 11 [1,4,0,2,10,6,3,0,8,7] [] [] t115573 = true := by
  decide +kernel
def t115572 : CertTree := (.conflictDup 0 3 8 10)
theorem t115572_ok : checkTreeNode 11 72 11 [1,4,10,2,0,6,3,0,8,7] [] [] t115572 = true := by
  decide +kernel
def t115571 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t115571_ok : checkTreeNode 11 72 11 [1,4,0,2,0,6,3,0,8,7] [10] [] t115571 = true := by
  decide +kernel
def t77121 : CertTree := (.conflictDup 5 7 8 10)
theorem t77121_ok : checkTreeNode 11 72 10 [1,0,0,2,4,9,3,8,7,5] [] [] t77121 = true := by
  decide +kernel
def t77120 : CertTree := (.conflictDup 2 5 7 9)
theorem t77120_ok : checkTreeNode 11 72 10 [1,0,9,2,4,0,3,8,7,5] [] [] t77120 = true := by
  decide +kernel
def t77119 : CertTree := (.advance 0 2 t115593)
theorem t77119_ok : checkTreeNode 11 72 10 [1,9,0,2,4,0,3,8,7,5] [] [] t77119 = true := by
  dsimp only [t77119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115593_ok]
  decide +kernel
def t77118 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t77118_ok : checkTreeNode 11 72 10 [1,0,0,2,4,0,3,8,7,5] [9] [] t77118 = true := by
  decide +kernel
def t77117 : CertTree := (.branch false t115589 [(2,t115590),(5,t115591),(7,t115592)])
theorem t77117_ok : checkTreeNode 11 72 10 [1,8,0,2,4,0,3,0,7,5] [] [] t77117 = true := by
  dsimp only [t77117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115589_ok,t115590_ok,t115591_ok,t115592_ok]
  decide +kernel
def t77116 : CertTree := (.conflictDup 6 8 8 10)
theorem t77116_ok : checkTreeNode 11 72 10 [1,0,4,2,0,8,3,9,7,5] [] [] t77116 = true := by
  decide +kernel
def t77115 : CertTree := (.conflictDup 3 5 5 7)
theorem t77115_ok : checkTreeNode 11 72 10 [1,0,4,2,9,8,3,0,7,5] [] [] t77115 = true := by
  decide +kernel
def t77114 : CertTree := (.dual 5 [(1,p 0x132107162948),(1,p 0x2108162948),(1,p 0x8420294a)] [])
theorem t77114_ok : checkTreeNode 11 72 10 [1,9,4,2,0,8,3,0,7,5] [] [] t77114 = true := by
  decide +kernel
def t77113 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t77113_ok : checkTreeNode 11 72 10 [1,0,4,2,0,8,3,0,7,5] [9] [] t77113 = true := by
  decide +kernel
def t77112 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t77112_ok : checkTreeNode 11 72 10 [1,4,0,2,0,9,3,8,7,6] [] [] t77112 = true := by
  decide +kernel
def t77111 : CertTree := (.conflictDup 3 5 6 8)
theorem t77111_ok : checkTreeNode 11 72 10 [1,4,0,2,9,0,3,8,7,6] [] [] t77111 = true := by
  decide +kernel
def t77110 : CertTree := (.conflictDup 1 3 8 10)
theorem t77110_ok : checkTreeNode 11 72 10 [1,4,9,2,0,0,3,8,7,6] [] [] t77110 = true := by
  decide +kernel
def t77109 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t77109_ok : checkTreeNode 11 72 10 [1,4,0,2,0,0,3,8,7,6] [9] [] t77109 = true := by
  decide +kernel
def t77108 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t77108_ok : checkTreeNode 11 72 10 [1,4,0,2,0,8,3,9,7,6] [] [] t77108 = true := by
  decide +kernel
def t77107 : CertTree := (.conflictDup 3 5 5 7)
theorem t77107_ok : checkTreeNode 11 72 10 [1,4,0,2,9,8,3,0,7,6] [] [] t77107 = true := by
  decide +kernel
def t77106 : CertTree := (.conflictDup 1 3 8 10)
theorem t77106_ok : checkTreeNode 11 72 10 [1,4,9,2,0,8,3,0,7,6] [] [] t77106 = true := by
  decide +kernel
def t77105 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] [])
theorem t77105_ok : checkTreeNode 11 72 10 [1,4,0,2,0,8,3,0,7,6] [9] [] t77105 = true := by
  decide +kernel
def t77104 : CertTree := (.advance 3 5 t115588)
theorem t77104_ok : checkTreeNode 11 72 10 [1,4,0,2,8,0,3,9,7,6] [] [] t77104 = true := by
  dsimp only [t77104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115588_ok]
  decide +kernel
def t77103 : CertTree := (.advance 3 5 t115587)
theorem t77103_ok : checkTreeNode 11 72 10 [1,4,0,2,8,9,3,0,7,6] [] [] t77103 = true := by
  dsimp only [t77103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115587_ok]
  decide +kernel
def t77102 : CertTree := (.conflictDup 1 3 8 10)
theorem t77102_ok : checkTreeNode 11 72 10 [1,4,9,2,8,0,3,0,7,6] [] [] t77102 = true := by
  decide +kernel
def t77101 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t77101_ok : checkTreeNode 11 72 10 [1,4,0,2,8,0,3,0,7,6] [9] [] t77101 = true := by
  decide +kernel
def t77100 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t77100_ok : checkTreeNode 11 72 10 [1,4,0,2,0,9,3,7,8,6] [] [] t77100 = true := by
  decide +kernel
def t77099 : CertTree := (.advance 6 8 t115586)
theorem t77099_ok : checkTreeNode 11 72 10 [1,4,0,2,9,0,3,7,8,6] [] [] t77099 = true := by
  dsimp only [t77099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115586_ok]
  decide +kernel
def t77098 : CertTree := (.conflictDup 0 3 8 10)
theorem t77098_ok : checkTreeNode 11 72 10 [1,4,9,2,0,0,3,7,8,6] [] [] t77098 = true := by
  decide +kernel
def t77097 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t77097_ok : checkTreeNode 11 72 10 [1,4,0,2,0,0,3,7,8,6] [9] [] t77097 = true := by
  decide +kernel
def t77096 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t77096_ok : checkTreeNode 11 72 10 [1,4,0,2,0,7,3,9,8,6] [] [] t77096 = true := by
  decide +kernel
def t77095 : CertTree := (.advance 5 7 t115585)
theorem t77095_ok : checkTreeNode 11 72 10 [1,4,0,2,9,7,3,0,8,6] [] [] t77095 = true := by
  dsimp only [t77095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115585_ok]
  decide +kernel
def t77094 : CertTree := (.conflictDup 0 3 8 10)
theorem t77094_ok : checkTreeNode 11 72 10 [1,4,9,2,0,7,3,0,8,6] [] [] t77094 = true := by
  decide +kernel
def t77093 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t77093_ok : checkTreeNode 11 72 10 [1,4,0,2,0,7,3,0,8,6] [9] [] t77093 = true := by
  decide +kernel
def t77092 : CertTree := (.branch false t115581 [(2,t115582),(5,t115583),(7,t115584)])
theorem t77092_ok : checkTreeNode 11 72 10 [1,4,0,2,7,0,3,0,8,6] [] [] t77092 = true := by
  dsimp only [t77092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115581_ok,t115582_ok,t115583_ok,t115584_ok]
  decide +kernel
def t77091 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t77091_ok : checkTreeNode 11 72 10 [1,4,0,2,0,9,3,8,6,7] [] [] t77091 = true := by
  decide +kernel
def t77090 : CertTree := (.conflictDup 3 5 6 8)
theorem t77090_ok : checkTreeNode 11 72 10 [1,4,0,2,9,0,3,8,6,7] [] [] t77090 = true := by
  decide +kernel
def t77089 : CertTree := (.conflictDup 1 3 8 10)
theorem t77089_ok : checkTreeNode 11 72 10 [1,4,9,2,0,0,3,8,6,7] [] [] t77089 = true := by
  decide +kernel
def t77088 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t77088_ok : checkTreeNode 11 72 10 [1,4,0,2,0,0,3,8,6,7] [9] [] t77088 = true := by
  decide +kernel
def t77087 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t77087_ok : checkTreeNode 11 72 10 [1,4,0,2,0,8,3,9,6,7] [] [] t77087 = true := by
  decide +kernel
def t77086 : CertTree := (.conflictDup 3 5 5 7)
theorem t77086_ok : checkTreeNode 11 72 10 [1,4,0,2,9,8,3,0,6,7] [] [] t77086 = true := by
  decide +kernel
def t77085 : CertTree := (.conflictDup 1 3 8 10)
theorem t77085_ok : checkTreeNode 11 72 10 [1,4,9,2,0,8,3,0,6,7] [] [] t77085 = true := by
  decide +kernel
def t77084 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t77084_ok : checkTreeNode 11 72 10 [1,4,0,2,0,8,3,0,6,7] [9] [] t77084 = true := by
  decide +kernel
def t77083 : CertTree := (.advance 3 5 t115580)
theorem t77083_ok : checkTreeNode 11 72 10 [1,4,0,2,8,0,3,9,6,7] [] [] t77083 = true := by
  dsimp only [t77083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115580_ok]
  decide +kernel
def t77082 : CertTree := (.advance 3 5 t115579)
theorem t77082_ok : checkTreeNode 11 72 10 [1,4,0,2,8,9,3,0,6,7] [] [] t77082 = true := by
  dsimp only [t77082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115579_ok]
  decide +kernel
def t77081 : CertTree := (.conflictDup 1 3 8 10)
theorem t77081_ok : checkTreeNode 11 72 10 [1,4,9,2,8,0,3,0,6,7] [] [] t77081 = true := by
  decide +kernel
def t77080 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t77080_ok : checkTreeNode 11 72 10 [1,4,0,2,8,0,3,0,6,7] [9] [] t77080 = true := by
  decide +kernel
def t77079 : CertTree := (.branch false t115575 [(2,t115576),(4,t115577),(5,t115578)])
theorem t77079_ok : checkTreeNode 11 72 10 [1,4,0,2,0,0,3,6,8,7] [] [] t77079 = true := by
  dsimp only [t77079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115575_ok,t115576_ok,t115577_ok,t115578_ok]
  decide +kernel
def t77078 : CertTree := (.branch false t115571 [(2,t115572),(4,t115573),(7,t115574)])
theorem t77078_ok : checkTreeNode 11 72 10 [1,4,0,2,0,6,3,0,8,7] [] [] t77078 = true := by
  dsimp only [t77078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115571_ok,t115572_ok,t115573_ok,t115574_ok]
  decide +kernel
def t44004 : CertTree := (.branch false t77118 [(1,t77119),(2,t77120),(5,t77121)])
theorem t44004_ok : checkTreeNode 11 72 9 [1,0,0,2,4,0,3,8,7,5] [] [] t44004 = true := by
  dsimp only [t44004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77118_ok,t77119_ok,t77120_ok,t77121_ok]
  decide +kernel
def t44003 : CertTree := (.conflictDup 4 6 8 10)
theorem t44003_ok : checkTreeNode 11 72 9 [1,0,0,2,4,8,3,0,7,5] [] [] t44003 = true := by
  decide +kernel
def t44002 : CertTree := (.dual 10001 [(417,p 0x2a520e4c731439881cc3162882),(833,p 0x2a520e447314318818c3162882)] [])
theorem t44002_ok : checkTreeNode 11 72 9 [1,0,8,2,4,0,3,0,7,5] [] [] t44002 = true := by
  decide +kernel
def t44001 : CertTree := (.advance 0 2 t77117)
theorem t44001_ok : checkTreeNode 11 72 9 [1,8,0,2,4,0,3,0,7,5] [] [] t44001 = true := by
  dsimp only [t44001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77117_ok]
  decide +kernel
def t44000 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t44000_ok : checkTreeNode 11 72 9 [1,0,0,2,4,0,3,0,7,5] [8] [] t44000 = true := by
  decide +kernel
def t43999 : CertTree := (.dual 6 [(1,p 0x89a314818a3122082)] [])
theorem t43999_ok : checkTreeNode 11 72 9 [1,0,4,2,0,0,3,8,7,5] [] [] t43999 = true := by
  decide +kernel
def t43998 : CertTree := (.branch false t77113 [(1,t77114),(4,t77115),(7,t77116)])
theorem t43998_ok : checkTreeNode 11 72 9 [1,0,4,2,0,8,3,0,7,5] [] [] t43998 = true := by
  dsimp only [t43998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77113_ok,t77114_ok,t77115_ok,t77116_ok]
  decide +kernel
def t43997 : CertTree := (.dual 10001 [(417,p 0x2a520e4c731439881cc3162882),(833,p 0x2a520e447314318818c3162882)] [])
theorem t43997_ok : checkTreeNode 11 72 9 [1,0,4,2,8,0,3,0,7,5] [] [] t43997 = true := by
  decide +kernel
def t43996 : CertTree := (.conflictDup 1 3 8 10)
theorem t43996_ok : checkTreeNode 11 72 9 [1,8,4,2,0,0,3,0,7,5] [] [] t43996 = true := by
  decide +kernel
def t43995 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t43995_ok : checkTreeNode 11 72 9 [1,0,4,2,0,0,3,0,7,5] [8] [] t43995 = true := by
  decide +kernel
def t43994 : CertTree := (.branch false t77109 [(2,t77110),(4,t77111),(5,t77112)])
theorem t43994_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,3,8,7,6] [] [] t43994 = true := by
  dsimp only [t43994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77109_ok,t77110_ok,t77111_ok,t77112_ok]
  decide +kernel
def t43993 : CertTree := (.branch false t77105 [(2,t77106),(4,t77107),(7,t77108)])
theorem t43993_ok : checkTreeNode 11 72 9 [1,4,0,2,0,8,3,0,7,6] [] [] t43993 = true := by
  dsimp only [t43993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77105_ok,t77106_ok,t77107_ok,t77108_ok]
  decide +kernel
def t43992 : CertTree := (.branch false t77101 [(2,t77102),(5,t77103),(7,t77104)])
theorem t43992_ok : checkTreeNode 11 72 9 [1,4,0,2,8,0,3,0,7,6] [] [] t43992 = true := by
  dsimp only [t43992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77101_ok,t77102_ok,t77103_ok,t77104_ok]
  decide +kernel
def t43991 : CertTree := (.conflictDup 0 3 8 10)
theorem t43991_ok : checkTreeNode 11 72 9 [1,4,8,2,0,0,3,0,7,6] [] [] t43991 = true := by
  decide +kernel
def t43990 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t43990_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,3,0,7,6] [8] [] t43990 = true := by
  decide +kernel
def t43989 : CertTree := (.branch false t77097 [(2,t77098),(4,t77099),(5,t77100)])
theorem t43989_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,3,7,8,6] [] [] t43989 = true := by
  dsimp only [t43989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77097_ok,t77098_ok,t77099_ok,t77100_ok]
  decide +kernel
def t43988 : CertTree := (.dual 7 [(1,p 0x54a4a0524e25261e39482c418820c2)] [])
theorem t43988_ok : checkTreeNode 11 72 9 [1,4,0,2,0,8,3,7,0,6] [] [] t43988 = true := by
  decide +kernel
def t43987 : CertTree := (.conflictDup 3 5 6 8)
theorem t43987_ok : checkTreeNode 11 72 9 [1,4,0,2,8,0,3,7,0,6] [] [] t43987 = true := by
  decide +kernel
def t43986 : CertTree := (.conflictDup 2 4 6 8)
theorem t43986_ok : checkTreeNode 11 72 9 [1,4,8,2,0,0,3,7,0,6] [] [] t43986 = true := by
  decide +kernel
def t43985 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t43985_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,3,7,0,6] [8] [] t43985 = true := by
  decide +kernel
def t43984 : CertTree := (.branch false t77093 [(2,t77094),(4,t77095),(7,t77096)])
theorem t43984_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,3,0,8,6] [] [] t43984 = true := by
  dsimp only [t43984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77093_ok,t77094_ok,t77095_ok,t77096_ok]
  decide +kernel
def t43983 : CertTree := (.dual 7 [(1,p 0x54a4a0524e25261e39482c418820c2)] [])
theorem t43983_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,3,8,0,6] [] [] t43983 = true := by
  decide +kernel
def t43982 : CertTree := (.conflictDup 3 5 5 7)
theorem t43982_ok : checkTreeNode 11 72 9 [1,4,0,2,8,7,3,0,0,6] [] [] t43982 = true := by
  decide +kernel
def t43981 : CertTree := (.conflictDup 2 4 5 7)
theorem t43981_ok : checkTreeNode 11 72 9 [1,4,8,2,0,7,3,0,0,6] [] [] t43981 = true := by
  decide +kernel
def t43980 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t43980_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,3,0,0,6] [8] [] t43980 = true := by
  decide +kernel
def t43979 : CertTree := (.advance 3 5 t77092)
theorem t43979_ok : checkTreeNode 11 72 9 [1,4,0,2,7,0,3,0,8,6] [] [] t43979 = true := by
  dsimp only [t43979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77092_ok]
  decide +kernel
def t43978 : CertTree := (.dual 10000 [(741,p 0x54a4a0524e4c831441882c518828c2),(370,p 0x54a4a0524e44731439882c518828c2)] [])
theorem t43978_ok : checkTreeNode 11 72 9 [1,4,0,2,7,0,3,8,0,6] [] [] t43978 = true := by
  decide +kernel
def t43977 : CertTree := (.dual 10 [(1,p 0x5552907128308414420834518828c2),(3,p 0x4a52)] [])
theorem t43977_ok : checkTreeNode 11 72 9 [1,4,0,2,7,8,3,0,0,6] [] [] t43977 = true := by
  decide +kernel
def t43976 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t43976_ok : checkTreeNode 11 72 9 [1,4,8,2,7,0,3,0,0,6] [] [] t43976 = true := by
  decide +kernel
def t43975 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t43975_ok : checkTreeNode 11 72 9 [1,4,0,2,7,0,3,0,0,6] [8] [] t43975 = true := by
  decide +kernel
def t43974 : CertTree := (.branch false t77088 [(2,t77089),(4,t77090),(5,t77091)])
theorem t43974_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,3,8,6,7] [] [] t43974 = true := by
  dsimp only [t43974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77088_ok,t77089_ok,t77090_ok,t77091_ok]
  decide +kernel
def t43973 : CertTree := (.branch false t77084 [(2,t77085),(4,t77086),(7,t77087)])
theorem t43973_ok : checkTreeNode 11 72 9 [1,4,0,2,0,8,3,0,6,7] [] [] t43973 = true := by
  dsimp only [t43973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77084_ok,t77085_ok,t77086_ok,t77087_ok]
  decide +kernel
def t43972 : CertTree := (.branch false t77080 [(2,t77081),(5,t77082),(7,t77083)])
theorem t43972_ok : checkTreeNode 11 72 9 [1,4,0,2,8,0,3,0,6,7] [] [] t43972 = true := by
  dsimp only [t43972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77080_ok,t77081_ok,t77082_ok,t77083_ok]
  decide +kernel
def t43971 : CertTree := (.conflictDup 0 3 8 10)
theorem t43971_ok : checkTreeNode 11 72 9 [1,4,8,2,0,0,3,0,6,7] [] [] t43971 = true := by
  decide +kernel
def t43970 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t43970_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,3,0,6,7] [8] [] t43970 = true := by
  decide +kernel
def t43969 : CertTree := (.advance 6 8 t77079)
theorem t43969_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,3,6,8,7] [] [] t43969 = true := by
  dsimp only [t43969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77079_ok]
  decide +kernel
def t43968 : CertTree := (.dual 6 [(1,p 0x54a4a04a4e25261e394824418820c2)] [])
theorem t43968_ok : checkTreeNode 11 72 9 [1,4,0,2,0,8,3,6,0,7] [] [] t43968 = true := by
  decide +kernel
def t43967 : CertTree := (.dual 10 [(1,p 0x54a4a0524e448314418834518828c2),(4,p 0x4a52)] [])
theorem t43967_ok : checkTreeNode 11 72 9 [1,4,0,2,8,0,3,6,0,7] [] [] t43967 = true := by
  decide +kernel
def t43966 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t43966_ok : checkTreeNode 11 72 9 [1,4,8,2,0,0,3,6,0,7] [] [] t43966 = true := by
  decide +kernel
def t43965 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t43965_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,3,6,0,7] [8] [] t43965 = true := by
  decide +kernel
def t43964 : CertTree := (.advance 5 7 t77078)
theorem t43964_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,3,0,8,7] [] [] t43964 = true := by
  dsimp only [t43964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77078_ok]
  decide +kernel
def t43963 : CertTree := (.dual 6 [(1,p 0x54a4a04a4e25261e394824418820c2)] [])
theorem t43963_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,3,8,0,7] [] [] t43963 = true := by
  decide +kernel
def t43962 : CertTree := (.dual 10 [(1,p 0x5552907128308414420834518828c2),(3,p 0x4a52)] [])
theorem t43962_ok : checkTreeNode 11 72 9 [1,4,0,2,8,6,3,0,0,7] [] [] t43962 = true := by
  decide +kernel
def t43961 : CertTree := (.dual 2 [(1,p 0x1544841c314a)] [])
theorem t43961_ok : checkTreeNode 11 72 9 [1,4,8,2,0,6,3,0,0,7] [] [] t43961 = true := by
  decide +kernel
def t43960 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t43960_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,3,0,0,7] [8] [] t43960 = true := by
  decide +kernel
def t21503 : CertTree := (.branch false t44000 [(1,t44001),(2,t44002),(5,t44003),(7,t44004)])
theorem t21503_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,3,0,7,5] [] [] t21503 = true := by
  dsimp only [t21503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44000_ok,t44001_ok,t44002_ok,t44003_ok,t44004_ok]
  decide +kernel
def t21502 : CertTree := (.dual 10000 [(1111,p 0xa94940a49c89062883105962882),(556,p 0x1325280a1082)] [])
theorem t21502_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,3,7,0,5] [] [] t21502 = true := by
  decide +kernel
def t21501 : CertTree := (.dual 10005 [(667,p 0xaaa520e290614828a41079e3882),(1000,p 0x29290a1082)] [])
theorem t21501_ok : checkTreeNode 11 72 8 [1,0,0,2,4,7,3,0,0,5] [] [] t21501 = true := by
  decide +kernel
def t21500 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x264210)] [])
theorem t21500_ok : checkTreeNode 11 72 8 [1,0,7,2,4,0,3,0,0,5] [] [] t21500 = true := by
  decide +kernel
def t21499 : CertTree := (.dual 10003 [(213,p 0xaaa520e54931449883c518828c2),(851,p 0xaaa520e44831439882c518828c2),(425,p 0x264210),(2341,p 0x4a52)] [])
theorem t21499_ok : checkTreeNode 11 72 8 [1,7,0,2,4,0,3,0,0,5] [] [] t21499 = true := by
  decide +kernel
def t21498 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873106962882),(2,p 0x1554a41c88e62863105922082),(2,p 0x2a52103c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t21498_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,3,0,0,5] [7] [] t21498 = true := by
  decide +kernel
def t21497 : CertTree := (.branch false t43995 [(1,t43996),(4,t43997),(5,t43998),(7,t43999)])
theorem t21497_ok : checkTreeNode 11 72 8 [1,0,4,2,0,0,3,0,7,5] [] [] t21497 = true := by
  dsimp only [t21497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43995_ok,t43996_ok,t43997_ok,t43998_ok,t43999_ok]
  decide +kernel
def t21496 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t21496_ok : checkTreeNode 11 72 8 [1,0,4,2,0,0,3,7,0,5] [] [] t21496 = true := by
  decide +kernel
def t21495 : CertTree := (.dual 10002 [(1111,p 0xaaa520e25061e394818a3122082),(556,p 0x2a890838b14a4122082)] [])
theorem t21495_ok : checkTreeNode 11 72 8 [1,0,4,2,0,7,3,0,0,5] [] [] t21495 = true := by
  decide +kernel
def t21494 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x264210)] [])
theorem t21494_ok : checkTreeNode 11 72 8 [1,0,4,2,7,0,3,0,0,5] [] [] t21494 = true := by
  decide +kernel
def t21493 : CertTree := (.dual 10001 [(1429,p 0x154c841c79a2948),(1428,p 0x1544841c79a2948),(714,p 0x1544841c7962948),(715,p 0xaa2420e)] [])
theorem t21493_ok : checkTreeNode 11 72 8 [1,7,4,2,0,0,3,0,0,5] [] [] t21493 = true := by
  decide +kernel
def t21492 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t21492_ok : checkTreeNode 11 72 8 [1,0,4,2,0,0,3,0,0,5] [7] [] t21492 = true := by
  decide +kernel
def t21491 : CertTree := (.branch false t43990 [(2,t43991),(4,t43992),(5,t43993),(7,t43994)])
theorem t21491_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,3,0,7,6] [] [] t21491 = true := by
  dsimp only [t21491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43990_ok,t43991_ok,t43992_ok,t43993_ok,t43994_ok]
  decide +kernel
def t21490 : CertTree := (.branch false t43985 [(2,t43986),(4,t43987),(5,t43988),(8,t43989)])
theorem t21490_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,3,7,0,6] [] [] t21490 = true := by
  dsimp only [t21490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43985_ok,t43986_ok,t43987_ok,t43988_ok,t43989_ok]
  decide +kernel
def t21489 : CertTree := (.branch false t43980 [(2,t43981),(4,t43982),(7,t43983),(8,t43984)])
theorem t21489_ok : checkTreeNode 11 72 8 [1,4,0,2,0,7,3,0,0,6] [] [] t21489 = true := by
  dsimp only [t21489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43980_ok,t43981_ok,t43982_ok,t43983_ok,t43984_ok]
  decide +kernel
def t21488 : CertTree := (.branch false t43975 [(2,t43976),(5,t43977),(7,t43978),(8,t43979)])
theorem t21488_ok : checkTreeNode 11 72 8 [1,4,0,2,7,0,3,0,0,6] [] [] t21488 = true := by
  dsimp only [t21488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43975_ok,t43976_ok,t43977_ok,t43978_ok,t43979_ok]
  decide +kernel
def t21487 : CertTree := (.dual 10001 [(1429,p 0x154c841c79a2948),(1428,p 0x1544841c79a2948),(714,p 0x1544841c7962948),(715,p 0xaa2420e)] [])
theorem t21487_ok : checkTreeNode 11 72 8 [1,4,7,2,0,0,3,0,0,6] [] [] t21487 = true := by
  decide +kernel
def t21486 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t21486_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,3,0,0,6] [7] [] t21486 = true := by
  decide +kernel
def t21485 : CertTree := (.branch false t43970 [(2,t43971),(4,t43972),(5,t43973),(7,t43974)])
theorem t21485_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,3,0,6,7] [] [] t21485 = true := by
  dsimp only [t21485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43970_ok,t43971_ok,t43972_ok,t43973_ok,t43974_ok]
  decide +kernel
def t21484 : CertTree := (.dual 9999 [(667,p 0x15294914a40a51c99e39482c518820c2),(666,p 0x15294914a40a51c89e39482c418820c2),(4667,p 0x5294)] [])
theorem t21484_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,3,7,6,0] [] [] t21484 = true := by
  decide +kernel
def t21483 : CertTree := (.dual 7 [(1,p 0x1529492a4a0e25061e39482c418820c2)] [])
theorem t21483_ok : checkTreeNode 11 72 8 [1,4,0,2,0,7,3,0,6,0] [] [] t21483 = true := by
  decide +kernel
def t21482 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2)] [])
theorem t21482_ok : checkTreeNode 11 72 8 [1,4,0,2,7,0,3,0,6,0] [] [] t21482 = true := by
  decide +kernel
def t21481 : CertTree := (.dual 10000 [(385,p 0x1529492a520e4cf1ca40e51852882942),(1153,p 0x54a524a9283913462902946),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t21481_ok : checkTreeNode 11 72 8 [1,4,7,2,0,0,3,0,6,0] [] [] t21481 = true := by
  decide +kernel
def t21480 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t21480_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,3,0,6,0] [7] [] t21480 = true := by
  decide +kernel
def t21479 : CertTree := (.branch false t43965 [(2,t43966),(4,t43967),(5,t43968),(8,t43969)])
theorem t21479_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,3,6,0,7] [] [] t21479 = true := by
  dsimp only [t21479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43965_ok,t43966_ok,t43967_ok,t43968_ok,t43969_ok]
  decide +kernel
def t21478 : CertTree := (.dual 9999 [(667,p 0x15294914a40a51c99e39482c518820c2),(666,p 0x15294914a40a51c89e39482c418820c2),(4667,p 0x5294)] [])
theorem t21478_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,3,6,7,0] [] [] t21478 = true := by
  decide +kernel
def t21477 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t21477_ok : checkTreeNode 11 72 8 [1,4,0,2,0,7,3,6,0,0] [] [] t21477 = true := by
  decide +kernel
def t21476 : CertTree := (.conflictDup 3 5 6 8)
theorem t21476_ok : checkTreeNode 11 72 8 [1,4,0,2,7,0,3,6,0,0] [] [] t21476 = true := by
  decide +kernel
def t21475 : CertTree := (.conflictDup 2 4 6 8)
theorem t21475_ok : checkTreeNode 11 72 8 [1,4,7,2,0,0,3,6,0,0] [] [] t21475 = true := by
  decide +kernel
def t21474 : CertTree := (.dual 30 [(1,p 0x2aa94940a49caa2394834518828c2),(2,p 0x2aa94940a49c89e31482c418820c2),(2,p 0x1554a4a079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t21474_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,3,6,0,0] [7] [] t21474 = true := by
  decide +kernel
def t21473 : CertTree := (.branch false t43960 [(2,t43961),(4,t43962),(7,t43963),(8,t43964)])
theorem t21473_ok : checkTreeNode 11 72 8 [1,4,0,2,0,6,3,0,0,7] [] [] t21473 = true := by
  dsimp only [t21473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43960_ok,t43961_ok,t43962_ok,t43963_ok,t43964_ok]
  decide +kernel
def t21472 : CertTree := (.dual 7 [(1,p 0x1529492a4a0e25061e39482c418820c2)] [])
theorem t21472_ok : checkTreeNode 11 72 8 [1,4,0,2,0,6,3,0,7,0] [] [] t21472 = true := by
  decide +kernel
def t21471 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t21471_ok : checkTreeNode 11 72 8 [1,4,0,2,0,6,3,7,0,0] [] [] t21471 = true := by
  decide +kernel
def t21470 : CertTree := (.conflictDup 3 5 5 7)
theorem t21470_ok : checkTreeNode 11 72 8 [1,4,0,2,7,6,3,0,0,0] [] [] t21470 = true := by
  decide +kernel
def t21469 : CertTree := (.conflictDup 2 4 5 7)
theorem t21469_ok : checkTreeNode 11 72 8 [1,4,7,2,0,6,3,0,0,0] [] [] t21469 = true := by
  decide +kernel
def t21468 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290622394834518828c2),(2,p 0x2aaaa520e21061e31482c418820c2),(2,p 0x55529081a29481c318818c2),(1,p 0x54a4a4294a),(9,p 0x5294)] [])
theorem t21468_ok : checkTreeNode 11 72 8 [1,4,0,2,0,6,3,0,0,0] [7] [] t21468 = true := by
  decide +kernel
def t7997 : CertTree := (.branch false t21498 [(1,t21499),(2,t21500),(5,t21501),(7,t21502),(8,t21503)])
theorem t7997_ok : checkTreeNode 11 72 7 [1,0,0,2,4,0,3,0,0,5] [] [] t7997 = true := by
  dsimp only [t7997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21498_ok,t21499_ok,t21500_ok,t21501_ok,t21502_ok,t21503_ok]
  decide +kernel
def t7996 : CertTree := (.branch false t21492 [(1,t21493),(4,t21494),(5,t21495),(7,t21496),(8,t21497)])
theorem t7996_ok : checkTreeNode 11 72 7 [1,0,4,2,0,0,3,0,0,5] [] [] t7996 = true := by
  dsimp only [t7996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21492_ok,t21493_ok,t21494_ok,t21495_ok,t21496_ok,t21497_ok]
  decide +kernel
def t7995 : CertTree := (.branch false t21486 [(2,t21487),(4,t21488),(5,t21489),(7,t21490),(8,t21491)])
theorem t7995_ok : checkTreeNode 11 72 7 [1,4,0,2,0,0,3,0,0,6] [] [] t7995 = true := by
  dsimp only [t7995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21486_ok,t21487_ok,t21488_ok,t21489_ok,t21490_ok,t21491_ok]
  decide +kernel
def t7994 : CertTree := (.branch false t21480 [(2,t21481),(4,t21482),(5,t21483),(7,t21484),(9,t21485)])
theorem t7994_ok : checkTreeNode 11 72 7 [1,4,0,2,0,0,3,0,6,0] [] [] t7994 = true := by
  dsimp only [t7994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21480_ok,t21481_ok,t21482_ok,t21483_ok,t21484_ok,t21485_ok]
  decide +kernel
def t7993 : CertTree := (.branch false t21474 [(2,t21475),(4,t21476),(5,t21477),(8,t21478),(9,t21479)])
theorem t7993_ok : checkTreeNode 11 72 7 [1,4,0,2,0,0,3,6,0,0] [] [] t7993 = true := by
  dsimp only [t7993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21474_ok,t21475_ok,t21476_ok,t21477_ok,t21478_ok,t21479_ok]
  decide +kernel
def t7992 : CertTree := (.branch false t21468 [(2,t21469),(4,t21470),(7,t21471),(8,t21472),(9,t21473)])
theorem t7992_ok : checkTreeNode 11 72 7 [1,4,0,2,0,6,3,0,0,0] [] [] t7992 = true := by
  dsimp only [t7992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21468_ok,t21469_ok,t21470_ok,t21471_ok,t21472_ok,t21473_ok]
  decide +kernel
def t7991 : CertTree := (.dual 10000 [(741,p 0x2aaaa520e4c831441882c518828c2),(370,p 0x2aaaa520e44731439882c518828c2),(2593,p 0x2a4a52)] [])
theorem t7991_ok : checkTreeNode 11 72 7 [1,4,0,2,6,0,3,0,0,0] [] [] t7991 = true := by
  decide +kernel
def t7990 : CertTree := (.dual 10000 [(263,p 0x2aaaa520e4cf1ca40e51852882942),(921,p 0xaaaa9483913462903146),(132,p 0xaaaa92838f3462903146),(263,p 0xaaa990838f2c52902946),(658,p 0x5494a4318c),(526,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t7990_ok : checkTreeNode 11 72 7 [1,4,6,2,0,0,3,0,0,0] [] [] t7990 = true := by
  decide +kernel
def t7989 : CertTree := (.dual 30 [(1,p 0x55554a41caa2394834518828c2),(2,p 0x55554a41c89e31482c418820c2),(2,p 0x1554a42079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t7989_ok : checkTreeNode 11 72 7 [1,4,0,2,0,0,3,0,0,0] [6] [] t7989 = true := by
  decide +kernel
def t2318 : CertTree := (.advance 3 5 t7997)
theorem t2318_ok : checkTreeNode 11 72 6 [1,0,0,2,4,0,3,0,0,5] [] [] t2318 = true := by
  dsimp only [t2318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7997_ok]
  decide +kernel
def t2317 : CertTree := (.dual 10003 [(526,p 0x2a529254a41c99062883106962882),(527,p 0x2a529254a41c89062873105962882),(526,p 0x529421080a1082),(263,p 0x294a0a1082),(5000,p 0x5294)] [])
theorem t2317_ok : checkTreeNode 11 72 6 [1,0,0,2,4,0,3,0,5,0] [] [] t2317 = true := by
  decide +kernel
def t2316 : CertTree := (.dual 10002 [(870,p 0x2aa94940a49c99062883106962882),(144,p 0x2aa94940949c68c62863105962882),(943,p 0x55325280a1082),(1304,p 0x2a4a52),(3840,p 0x5294)] [])
theorem t2316_ok : checkTreeNode 11 72 6 [1,0,0,2,4,0,3,5,0,0] [] [] t2316 = true := by
  decide +kernel
def t2315 : CertTree := (.dual 30 [(1,p 0x1555529071483084146962882),(2,p 0xaaaa9483884185922082),(2,p 0x1554a42038e1882),(1,p 0x1529290a1082),(9,p 0x5294)] [])
theorem t2315_ok : checkTreeNode 11 72 6 [1,0,0,2,4,5,3,0,0,0] [] [] t2315 = true := by
  decide +kernel
def t2314 : CertTree := (.dual 8 [(1,p 0x2aaaa520e3c7314398818c3162882),(1,p 0xaaa4210)] [])
theorem t2314_ok : checkTreeNode 11 72 6 [1,0,5,2,4,0,3,0,0,0] [] [] t2314 = true := by
  decide +kernel
def t2313 : CertTree := (.conflictDup 0 2 3 5)
theorem t2313_ok : checkTreeNode 11 72 6 [1,5,0,2,4,0,3,0,0,0] [] [] t2313 = true := by
  decide +kernel
def t2312 : CertTree := (.dual 30 [(1,p 0x55554a41ca9062873106962882),(2,p 0x55554a41c88e62863105922082),(2,p 0xaaa52103c631438e1882),(1,p 0x2a525218c60a1082),(9,p 0x5294)] [])
theorem t2312_ok : checkTreeNode 11 72 6 [1,0,0,2,4,0,3,0,0,0] [5] [] t2312 = true := by
  decide +kernel
def t2311 : CertTree := (.advance 2 4 t7996)
theorem t2311_ok : checkTreeNode 11 72 6 [1,0,4,2,0,0,3,0,0,5] [] [] t2311 = true := by
  dsimp only [t2311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7996_ok]
  decide +kernel
def t2310 : CertTree := (.dual 10000 [(385,p 0x2a529254a41c99e39481ca3162882),(1153,p 0x2a529254941c89a314814a3122082),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t2310_ok : checkTreeNode 11 72 6 [1,0,4,2,0,0,3,0,5,0] [] [] t2310 = true := by
  decide +kernel
def t2309 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c89e314818a3122082),(834,p 0x2aa94940949c89a314814a3122082),(416,p 0xaa64a50)] [])
theorem t2309_ok : checkTreeNode 11 72 6 [1,0,4,2,0,0,3,5,0,0] [] [] t2309 = true := by
  decide +kernel
def t2308 : CertTree := (.dual 8 [(1,p 0x2aaaa520e25061e394818a3122082),(1,p 0x1525290a1082)] [])
theorem t2308_ok : checkTreeNode 11 72 6 [1,0,4,2,0,5,3,0,0,0] [] [] t2308 = true := by
  decide +kernel
def t2307 : CertTree := (.dual 8 [(1,p 0x2aaaa520e3c7314398818c3162882),(1,p 0xaaa4210)] [])
theorem t2307_ok : checkTreeNode 11 72 6 [1,0,4,2,5,0,3,0,0,0] [] [] t2307 = true := by
  decide +kernel
def t2306 : CertTree := (.conflictDup 0 2 2 4)
theorem t2306_ok : checkTreeNode 11 72 6 [1,5,4,2,0,0,3,0,0,0] [] [] t2306 = true := by
  decide +kernel
def t2305 : CertTree := (.dual 30 [(1,p 0x55554a41caa2394818a3162882),(2,p 0x55554a41c89e314814a3122082),(2,p 0xaaa52103cd14a40e1882),(1,p 0xa94948d14a50a1082),(9,p 0x5294)] [])
theorem t2305_ok : checkTreeNode 11 72 6 [1,0,4,2,0,0,3,0,0,0] [5] [] t2305 = true := by
  decide +kernel
def t2304 : CertTree := (.branch false t7989 [(2,t7990),(4,t7991),(5,t7992),(7,t7993),(8,t7994),(9,t7995)])
theorem t2304_ok : checkTreeNode 11 72 6 [1,4,0,2,0,0,3,0,0,0] [] [] t2304 = true := by
  dsimp only [t2304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7989_ok,t7990_ok,t7991_ok,t7992_ok,t7993_ok,t7994_ok,t7995_ok]
  decide +kernel
def t476 : CertTree := (.branch false t2312 [(1,t2313),(2,t2314),(5,t2315),(7,t2316),(8,t2317),(9,t2318)])
theorem t476_ok : checkTreeNode 11 72 5 [1,0,0,2,4,0,3,0,0,0] [] [] t476 = true := by
  dsimp only [t476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2312_ok,t2313_ok,t2314_ok,t2315_ok,t2316_ok,t2317_ok,t2318_ok]
  decide +kernel
def t475 : CertTree := (.branch false t2305 [(1,t2306),(4,t2307),(5,t2308),(7,t2309),(8,t2310),(9,t2311)])
theorem t475_ok : checkTreeNode 11 72 5 [1,0,4,2,0,0,3,0,0,0] [] [] t475 = true := by
  dsimp only [t475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2305_ok,t2306_ok,t2307_ok,t2308_ok,t2309_ok,t2310_ok,t2311_ok]
  decide +kernel
def t474 : CertTree := (.advance 0 2 t2304)
theorem t474_ok : checkTreeNode 11 72 5 [1,4,0,2,0,0,3,0,0,0] [] [] t474 = true := by
  dsimp only [t474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2304_ok]
  decide +kernel
end Pure11L72
