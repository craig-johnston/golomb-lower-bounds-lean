import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t206586 : CertTree := (.conflictDup 4 6 8 11)
theorem t206586_ok : checkTreeNode 12 85 15 [1,9,0,4,8,11,7,6,14,3,2] [] [] t206586 = true := by
  decide +kernel
def t206585 : CertTree := (.conflictDup 0 3 5 8)
theorem t206585_ok : checkTreeNode 12 85 15 [1,9,14,4,8,11,7,6,0,3,2] [] [] t206585 = true := by
  decide +kernel
def t206584 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206584_ok : checkTreeNode 12 85 15 [1,9,0,4,8,11,7,6,0,3,2] [14] [] t206584 = true := by
  decide +kernel
def t206583 : CertTree := (.conflictDup 0 4 7 11)
theorem t206583_ok : checkTreeNode 12 85 15 [1,9,11,4,8,0,7,6,14,3,2] [] [] t206583 = true := by
  decide +kernel
def t206582 : CertTree := (.conflictDup 0 3 5 7)
theorem t206582_ok : checkTreeNode 12 85 15 [1,9,11,4,8,14,7,6,0,3,2] [] [] t206582 = true := by
  decide +kernel
def t206581 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t206581_ok : checkTreeNode 12 85 15 [1,9,11,4,8,0,7,6,0,3,2] [14] [] t206581 = true := by
  decide +kernel
def t206580 : CertTree := (.conflictDup 1 3 8 10)
theorem t206580_ok : checkTreeNode 12 85 15 [1,9,8,4,11,0,7,6,14,3,2] [] [] t206580 = true := by
  decide +kernel
def t206579 : CertTree := (.conflictDup 1 4 5 7)
theorem t206579_ok : checkTreeNode 12 85 15 [1,9,8,4,11,14,7,6,0,3,2] [] [] t206579 = true := by
  decide +kernel
def t206578 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t206578_ok : checkTreeNode 12 85 15 [1,9,8,4,11,0,7,6,0,3,2] [14] [] t206578 = true := by
  decide +kernel
def t206577 : CertTree := (.conflictDup 4 6 7 11)
theorem t206577_ok : checkTreeNode 12 85 15 [1,8,0,4,7,14,12,6,10,3,2] [] [] t206577 = true := by
  decide +kernel
def t206576 : CertTree := (.conflictDup 1 5 6 11)
theorem t206576_ok : checkTreeNode 12 85 15 [1,8,14,4,7,0,12,6,10,3,2] [] [] t206576 = true := by
  decide +kernel
def t206575 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206575_ok : checkTreeNode 12 85 15 [1,8,0,4,7,0,12,6,10,3,2] [14] [] t206575 = true := by
  decide +kernel
def t197322 : CertTree := (.branch false t206584 [(2,t206585),(8,t206586)])
theorem t197322_ok : checkTreeNode 12 85 14 [1,9,0,4,8,11,7,6,0,3,2] [] [] t197322 = true := by
  dsimp only [t197322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206584_ok,t206585_ok,t206586_ok]
  decide +kernel
def t197321 : CertTree := (.branch false t206581 [(5,t206582),(8,t206583)])
theorem t197321_ok : checkTreeNode 12 85 14 [1,9,11,4,8,0,7,6,0,3,2] [] [] t197321 = true := by
  dsimp only [t197321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206581_ok,t206582_ok,t206583_ok]
  decide +kernel
def t197320 : CertTree := (.branch false t206578 [(5,t206579),(8,t206580)])
theorem t197320_ok : checkTreeNode 12 85 14 [1,9,8,4,11,0,7,6,0,3,2] [] [] t197320 = true := by
  dsimp only [t197320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206578_ok,t206579_ok,t206580_ok]
  decide +kernel
def t197319 : CertTree := (.conflictDup 5 7 7 10)
theorem t197319_ok : checkTreeNode 12 85 14 [1,9,0,4,8,7,13,6,11,3,2] [] [] t197319 = true := by
  decide +kernel
def t197318 : CertTree := (.conflictDup 1 3 7 11)
theorem t197318_ok : checkTreeNode 12 85 14 [1,9,13,4,8,7,0,6,11,3,2] [] [] t197318 = true := by
  decide +kernel
def t197317 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t197317_ok : checkTreeNode 12 85 14 [1,9,0,4,8,7,0,6,11,3,2] [13] [] t197317 = true := by
  decide +kernel
def t197316 : CertTree := (.conflictDup 5 7 8 11)
theorem t197316_ok : checkTreeNode 12 85 14 [1,9,0,4,8,7,11,6,13,3,2] [] [] t197316 = true := by
  decide +kernel
def t197315 : CertTree := (.conflictDup 2 4 6 8)
theorem t197315_ok : checkTreeNode 12 85 14 [1,9,13,4,8,7,11,6,0,3,2] [] [] t197315 = true := by
  decide +kernel
def t197314 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197314_ok : checkTreeNode 12 85 14 [1,9,0,4,8,7,11,6,0,3,2] [13] [] t197314 = true := by
  decide +kernel
def t197313 : CertTree := (.conflictDup 5 7 7 10)
theorem t197313_ok : checkTreeNode 12 85 14 [1,9,0,4,7,13,8,6,12,3,2] [] [] t197313 = true := by
  decide +kernel
def t197312 : CertTree := (.conflictDup 2 4 8 11)
theorem t197312_ok : checkTreeNode 12 85 14 [1,9,13,4,7,0,8,6,12,3,2] [] [] t197312 = true := by
  decide +kernel
def t197311 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197311_ok : checkTreeNode 12 85 14 [1,9,0,4,7,0,8,6,12,3,2] [13] [] t197311 = true := by
  decide +kernel
def t197310 : CertTree := (.conflictDup 4 6 7 9)
theorem t197310_ok : checkTreeNode 12 85 14 [1,9,0,4,7,12,8,6,13,3,2] [] [] t197310 = true := by
  decide +kernel
def t197309 : CertTree := (.conflictDup 1 4 5 8)
theorem t197309_ok : checkTreeNode 12 85 14 [1,9,13,4,7,12,8,6,0,3,2] [] [] t197309 = true := by
  decide +kernel
def t197308 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197308_ok : checkTreeNode 12 85 14 [1,9,0,4,7,12,8,6,0,3,2] [13] [] t197308 = true := by
  decide +kernel
def t197307 : CertTree := (.conflictDup 2 4 8 10)
theorem t197307_ok : checkTreeNode 12 85 14 [1,9,12,4,7,0,8,6,13,3,2] [] [] t197307 = true := by
  decide +kernel
def t197306 : CertTree := (.conflictDup 1 3 5 7)
theorem t197306_ok : checkTreeNode 12 85 14 [1,9,12,4,7,13,8,6,0,3,2] [] [] t197306 = true := by
  decide +kernel
def t197305 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t197305_ok : checkTreeNode 12 85 14 [1,9,12,4,7,0,8,6,0,3,2] [13] [] t197305 = true := by
  decide +kernel
def t197304 : CertTree := (.conflictDup 6 8 8 11)
theorem t197304_ok : checkTreeNode 12 85 14 [1,9,0,4,7,8,12,6,13,3,2] [] [] t197304 = true := by
  decide +kernel
def t197303 : CertTree := (.conflictDup 1 4 5 8)
theorem t197303_ok : checkTreeNode 12 85 14 [1,9,13,4,7,8,12,6,0,3,2] [] [] t197303 = true := by
  decide +kernel
def t197302 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197302_ok : checkTreeNode 12 85 14 [1,9,0,4,7,8,12,6,0,3,2] [13] [] t197302 = true := by
  decide +kernel
def t197301 : CertTree := (.branch false t206575 [(2,t206576),(5,t206577)])
theorem t197301_ok : checkTreeNode 12 85 14 [1,8,0,4,7,0,12,6,10,3,2] [] [] t197301 = true := by
  dsimp only [t197301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206575_ok,t206576_ok,t206577_ok]
  decide +kernel
def t197300 : CertTree := (.conflictDup 5 7 7 11)
theorem t197300_ok : checkTreeNode 12 85 14 [1,8,0,4,7,13,10,6,12,3,2] [] [] t197300 = true := by
  decide +kernel
def t197299 : CertTree := (.conflictDup 2 4 8 11)
theorem t197299_ok : checkTreeNode 12 85 14 [1,8,13,4,7,0,10,6,12,3,2] [] [] t197299 = true := by
  decide +kernel
def t197298 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197298_ok : checkTreeNode 12 85 14 [1,8,0,4,7,0,10,6,12,3,2] [13] [] t197298 = true := by
  decide +kernel
def t197297 : CertTree := (.conflictDup 6 8 8 10)
theorem t197297_ok : checkTreeNode 12 85 14 [1,8,0,4,7,12,10,6,13,3,2] [] [] t197297 = true := by
  decide +kernel
def t197296 : CertTree := (.conflictDup 0 3 5 7)
theorem t197296_ok : checkTreeNode 12 85 14 [1,8,13,4,7,12,10,6,0,3,2] [] [] t197296 = true := by
  decide +kernel
def t197295 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197295_ok : checkTreeNode 12 85 14 [1,8,0,4,7,12,10,6,0,3,2] [13] [] t197295 = true := by
  decide +kernel
def t197294 : CertTree := (.conflictDup 6 8 8 11)
theorem t197294_ok : checkTreeNode 12 85 14 [1,8,0,4,7,10,12,6,13,3,2] [] [] t197294 = true := by
  decide +kernel
def t197293 : CertTree := (.conflictDup 0 3 5 7)
theorem t197293_ok : checkTreeNode 12 85 14 [1,8,13,4,7,10,12,6,0,3,2] [] [] t197293 = true := by
  decide +kernel
def t197292 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197292_ok : checkTreeNode 12 85 14 [1,8,0,4,7,10,12,6,0,3,2] [13] [] t197292 = true := by
  decide +kernel
def t177541 : CertTree := (.advance 6 8 t197322)
theorem t177541_ok : checkTreeNode 12 85 13 [1,9,0,4,8,11,7,6,0,3,2] [] [] t177541 = true := by
  dsimp only [t177541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197322_ok]
  decide +kernel
def t177540 : CertTree := (.advance 6 8 t197321)
theorem t177540_ok : checkTreeNode 12 85 13 [1,9,11,4,8,0,7,6,0,3,2] [] [] t177540 = true := by
  dsimp only [t177540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197321_ok]
  decide +kernel
def t177539 : CertTree := (.advance 6 8 t197320)
theorem t177539_ok : checkTreeNode 12 85 13 [1,9,8,4,11,0,7,6,0,3,2] [] [] t177539 = true := by
  dsimp only [t177539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197320_ok]
  decide +kernel
def t177538 : CertTree := (.conflictDup 5 7 8 11)
theorem t177538_ok : checkTreeNode 12 85 13 [1,8,0,4,11,10,7,6,12,3,2] [] [] t177538 = true := by
  decide +kernel
def t177537 : CertTree := (.conflictDup 0 3 4 6)
theorem t177537_ok : checkTreeNode 12 85 13 [1,8,12,4,11,10,7,6,0,3,2] [] [] t177537 = true := by
  decide +kernel
def t177536 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177536_ok : checkTreeNode 12 85 13 [1,8,0,4,11,10,7,6,0,3,2] [12] [] t177536 = true := by
  decide +kernel
def t177535 : CertTree := (.conflictDup 4 6 7 10)
theorem t177535_ok : checkTreeNode 12 85 13 [1,8,0,4,10,11,7,6,12,3,2] [] [] t177535 = true := by
  decide +kernel
def t177534 : CertTree := (.conflictDup 1 4 5 8)
theorem t177534_ok : checkTreeNode 12 85 13 [1,8,12,4,10,11,7,6,0,3,2] [] [] t177534 = true := by
  decide +kernel
def t177533 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177533_ok : checkTreeNode 12 85 13 [1,8,0,4,10,11,7,6,0,3,2] [12] [] t177533 = true := by
  decide +kernel
def t177532 : CertTree := (.conflictDup 2 4 8 10)
theorem t177532_ok : checkTreeNode 12 85 13 [1,8,11,4,10,0,7,6,12,3,2] [] [] t177532 = true := by
  decide +kernel
def t177531 : CertTree := (.conflictDup 2 5 5 8)
theorem t177531_ok : checkTreeNode 12 85 13 [1,8,11,4,10,12,7,6,0,3,2] [] [] t177531 = true := by
  decide +kernel
def t177530 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t177530_ok : checkTreeNode 12 85 13 [1,8,11,4,10,0,7,6,0,3,2] [12] [] t177530 = true := by
  decide +kernel
def t177529 : CertTree := (.conflictDup 3 5 8 10)
theorem t177529_ok : checkTreeNode 12 85 13 [1,8,10,4,11,0,7,6,12,3,2] [] [] t177529 = true := by
  decide +kernel
def t177528 : CertTree := (.conflictDup 2 5 5 8)
theorem t177528_ok : checkTreeNode 12 85 13 [1,8,10,4,11,12,7,6,0,3,2] [] [] t177528 = true := by
  decide +kernel
def t177527 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t177527_ok : checkTreeNode 12 85 13 [1,8,10,4,11,0,7,6,0,3,2] [12] [] t177527 = true := by
  decide +kernel
def t177526 : CertTree := (.conflictDup 5 7 8 10)
theorem t177526_ok : checkTreeNode 12 85 13 [1,10,9,4,0,7,8,6,12,3,2] [] [] t177526 = true := by
  decide +kernel
def t177525 : CertTree := (.conflictDup 1 3 4 6)
theorem t177525_ok : checkTreeNode 12 85 13 [1,10,9,4,12,7,8,6,0,3,2] [] [] t177525 = true := by
  decide +kernel
def t177524 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t177524_ok : checkTreeNode 12 85 13 [1,10,9,4,0,7,8,6,0,3,2] [12] [] t177524 = true := by
  decide +kernel
def t177523 : CertTree := (.branch false t197317 [(2,t197318),(6,t197319)])
theorem t177523_ok : checkTreeNode 12 85 13 [1,9,0,4,8,7,0,6,11,3,2] [] [] t177523 = true := by
  dsimp only [t177523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197317_ok,t197318_ok,t197319_ok]
  decide +kernel
def t177522 : CertTree := (.branch false t197314 [(2,t197315),(8,t197316)])
theorem t177522_ok : checkTreeNode 12 85 13 [1,9,0,4,8,7,11,6,0,3,2] [] [] t177522 = true := by
  dsimp only [t177522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197314_ok,t197315_ok,t197316_ok]
  decide +kernel
def t177521 : CertTree := (.conflictDup 4 6 7 10)
theorem t177521_ok : checkTreeNode 12 85 13 [1,8,0,4,12,7,11,6,10,3,2] [] [] t177521 = true := by
  decide +kernel
def t177520 : CertTree := (.conflictDup 0 3 7 11)
theorem t177520_ok : checkTreeNode 12 85 13 [1,8,12,4,0,7,11,6,10,3,2] [] [] t177520 = true := by
  decide +kernel
def t177519 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t177519_ok : checkTreeNode 12 85 13 [1,8,0,4,0,7,11,6,10,3,2] [12] [] t177519 = true := by
  decide +kernel
def t177518 : CertTree := (.conflictDup 5 7 8 11)
theorem t177518_ok : checkTreeNode 12 85 13 [1,8,0,4,11,7,10,6,12,3,2] [] [] t177518 = true := by
  decide +kernel
def t177517 : CertTree := (.conflictDup 2 4 6 8)
theorem t177517_ok : checkTreeNode 12 85 13 [1,8,12,4,11,7,10,6,0,3,2] [] [] t177517 = true := by
  decide +kernel
def t177516 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177516_ok : checkTreeNode 12 85 13 [1,8,0,4,11,7,10,6,0,3,2] [12] [] t177516 = true := by
  decide +kernel
def t177515 : CertTree := (.conflictDup 4 6 8 11)
theorem t177515_ok : checkTreeNode 12 85 13 [1,8,11,4,10,7,0,6,12,3,2] [] [] t177515 = true := by
  decide +kernel
def t177514 : CertTree := (.conflictDup 2 5 5 8)
theorem t177514_ok : checkTreeNode 12 85 13 [1,8,11,4,10,7,12,6,0,3,2] [] [] t177514 = true := by
  decide +kernel
def t177513 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t177513_ok : checkTreeNode 12 85 13 [1,8,11,4,10,7,0,6,0,3,2] [12] [] t177513 = true := by
  decide +kernel
def t177512 : CertTree := (.branch false t197311 [(2,t197312),(5,t197313)])
theorem t177512_ok : checkTreeNode 12 85 13 [1,9,0,4,7,0,8,6,12,3,2] [] [] t177512 = true := by
  dsimp only [t177512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197311_ok,t197312_ok,t197313_ok]
  decide +kernel
def t177511 : CertTree := (.branch false t197308 [(2,t197309),(8,t197310)])
theorem t177511_ok : checkTreeNode 12 85 13 [1,9,0,4,7,12,8,6,0,3,2] [] [] t177511 = true := by
  dsimp only [t177511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197308_ok,t197309_ok,t197310_ok]
  decide +kernel
def t177510 : CertTree := (.branch false t197305 [(5,t197306),(8,t197307)])
theorem t177510_ok : checkTreeNode 12 85 13 [1,9,12,4,7,0,8,6,0,3,2] [] [] t177510 = true := by
  dsimp only [t177510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197305_ok,t197306_ok,t197307_ok]
  decide +kernel
def t177509 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t177509_ok : checkTreeNode 12 85 13 [1,9,0,4,7,0,8,6,0,3,2] [12] [] t177509 = true := by
  decide +kernel
def t177508 : CertTree := (.conflictDup 4 6 8 10)
theorem t177508_ok : checkTreeNode 12 85 13 [1,9,0,4,7,8,0,6,12,3,2] [] [] t177508 = true := by
  decide +kernel
def t177507 : CertTree := (.branch false t197302 [(2,t197303),(8,t197304)])
theorem t177507_ok : checkTreeNode 12 85 13 [1,9,0,4,7,8,12,6,0,3,2] [] [] t177507 = true := by
  dsimp only [t177507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197302_ok,t197303_ok,t197304_ok]
  decide +kernel
def t177506 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t177506_ok : checkTreeNode 12 85 13 [1,9,12,4,7,8,0,6,0,3,2] [] [] t177506 = true := by
  decide +kernel
def t177505 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t177505_ok : checkTreeNode 12 85 13 [1,9,0,4,7,8,0,6,0,3,2] [12] [] t177505 = true := by
  decide +kernel
def t177504 : CertTree := (.advance 8 10 t197301)
theorem t177504_ok : checkTreeNode 12 85 13 [1,8,0,4,7,0,12,6,10,3,2] [] [] t177504 = true := by
  dsimp only [t177504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197301_ok]
  decide +kernel
def t177503 : CertTree := (.conflictDup 4 6 7 10)
theorem t177503_ok : checkTreeNode 12 85 13 [1,8,0,4,7,12,0,6,10,3,2] [] [] t177503 = true := by
  decide +kernel
def t177502 : CertTree := (.conflictDup 0 3 7 11)
theorem t177502_ok : checkTreeNode 12 85 13 [1,8,12,4,7,0,0,6,10,3,2] [] [] t177502 = true := by
  decide +kernel
def t177501 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t177501_ok : checkTreeNode 12 85 13 [1,8,0,4,7,0,0,6,10,3,2] [12] [] t177501 = true := by
  decide +kernel
def t177500 : CertTree := (.branch false t197298 [(2,t197299),(5,t197300)])
theorem t177500_ok : checkTreeNode 12 85 13 [1,8,0,4,7,0,10,6,12,3,2] [] [] t177500 = true := by
  dsimp only [t177500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197298_ok,t197299_ok,t197300_ok]
  decide +kernel
def t177499 : CertTree := (.branch false t197295 [(2,t197296),(8,t197297)])
theorem t177499_ok : checkTreeNode 12 85 13 [1,8,0,4,7,12,10,6,0,3,2] [] [] t177499 = true := by
  dsimp only [t177499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197295_ok,t197296_ok,t197297_ok]
  decide +kernel
def t177498 : CertTree := (.conflictDup 2 4 6 8)
theorem t177498_ok : checkTreeNode 12 85 13 [1,8,12,4,7,0,10,6,0,3,2] [] [] t177498 = true := by
  decide +kernel
def t177497 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t177497_ok : checkTreeNode 12 85 13 [1,8,0,4,7,0,10,6,0,3,2] [12] [] t177497 = true := by
  decide +kernel
def t177496 : CertTree := (.conflictDup 4 6 8 11)
theorem t177496_ok : checkTreeNode 12 85 13 [1,8,0,4,7,10,0,6,12,3,2] [] [] t177496 = true := by
  decide +kernel
def t177495 : CertTree := (.branch false t197292 [(2,t197293),(8,t197294)])
theorem t177495_ok : checkTreeNode 12 85 13 [1,8,0,4,7,10,12,6,0,3,2] [] [] t177495 = true := by
  dsimp only [t177495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197292_ok,t197293_ok,t197294_ok]
  decide +kernel
def t177494 : CertTree := (.conflictDup 0 3 3 6)
theorem t177494_ok : checkTreeNode 12 85 13 [1,8,12,4,7,10,0,6,0,3,2] [] [] t177494 = true := by
  decide +kernel
def t177493 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t177493_ok : checkTreeNode 12 85 13 [1,8,0,4,7,10,0,6,0,3,2] [12] [] t177493 = true := by
  decide +kernel
def t144617 : CertTree := (.dual 10 [(1,p 0x2239482c418820c2),(2,p 0x529418c6)] [])
theorem t144617_ok : checkTreeNode 12 85 12 [1,9,0,4,0,8,7,6,11,3,2] [] [] t144617 = true := by
  decide +kernel
def t144616 : CertTree := (.conflictDup 3 5 5 7)
theorem t144616_ok : checkTreeNode 12 85 12 [1,9,0,4,11,8,7,6,0,3,2] [] [] t144616 = true := by
  decide +kernel
def t144615 : CertTree := (.conflictDup 0 3 5 8)
theorem t144615_ok : checkTreeNode 12 85 12 [1,9,11,4,0,8,7,6,0,3,2] [] [] t144615 = true := by
  decide +kernel
def t144614 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t144614_ok : checkTreeNode 12 85 12 [1,9,0,4,0,8,7,6,0,3,2] [11] [] t144614 = true := by
  decide +kernel
def t144613 : CertTree := (.dual 25 [(1,p 0x44831431882c418820c2),(2,p 0x44731431882c418820c2),(1,p 0x447314318824318818c2)] [])
theorem t144613_ok : checkTreeNode 12 85 12 [1,9,0,4,8,0,7,6,11,3,2] [] [] t144613 = true := by
  decide +kernel
def t144612 : CertTree := (.advance 3 5 t177541)
theorem t144612_ok : checkTreeNode 12 85 12 [1,9,0,4,8,11,7,6,0,3,2] [] [] t144612 = true := by
  dsimp only [t144612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177541_ok]
  decide +kernel
def t144611 : CertTree := (.advance 3 5 t177540)
theorem t144611_ok : checkTreeNode 12 85 12 [1,9,11,4,8,0,7,6,0,3,2] [] [] t144611 = true := by
  dsimp only [t144611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177540_ok]
  decide +kernel
def t144610 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t144610_ok : checkTreeNode 12 85 12 [1,9,0,4,8,0,7,6,0,3,2] [11] [] t144610 = true := by
  decide +kernel
def t144609 : CertTree := (.conflictDup 0 4 7 11)
theorem t144609_ok : checkTreeNode 12 85 12 [1,9,8,4,0,0,7,6,11,3,2] [] [] t144609 = true := by
  decide +kernel
def t144608 : CertTree := (.conflictDup 0 3 5 7)
theorem t144608_ok : checkTreeNode 12 85 12 [1,9,8,4,0,11,7,6,0,3,2] [] [] t144608 = true := by
  decide +kernel
def t144607 : CertTree := (.advance 2 4 t177539)
theorem t144607_ok : checkTreeNode 12 85 12 [1,9,8,4,11,0,7,6,0,3,2] [] [] t144607 = true := by
  dsimp only [t144607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177539_ok]
  decide +kernel
def t144606 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t144606_ok : checkTreeNode 12 85 12 [1,9,8,4,0,0,7,6,0,3,2] [11] [] t144606 = true := by
  decide +kernel
def t144605 : CertTree := (.conflictDup 5 7 7 9)
theorem t144605_ok : checkTreeNode 12 85 12 [1,8,0,4,0,10,7,6,11,3,2] [] [] t144605 = true := by
  decide +kernel
def t144604 : CertTree := (.branch false t177536 [(2,t177537),(8,t177538)])
theorem t144604_ok : checkTreeNode 12 85 12 [1,8,0,4,11,10,7,6,0,3,2] [] [] t144604 = true := by
  dsimp only [t144604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177536_ok,t177537_ok,t177538_ok]
  decide +kernel
def t144603 : CertTree := (.conflictDup 1 4 5 8)
theorem t144603_ok : checkTreeNode 12 85 12 [1,8,11,4,0,10,7,6,0,3,2] [] [] t144603 = true := by
  decide +kernel
def t144602 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t144602_ok : checkTreeNode 12 85 12 [1,8,0,4,0,10,7,6,0,3,2] [11] [] t144602 = true := by
  decide +kernel
def t144601 : CertTree := (.conflictDup 3 5 8 10)
theorem t144601_ok : checkTreeNode 12 85 12 [1,8,0,4,10,0,7,6,11,3,2] [] [] t144601 = true := by
  decide +kernel
def t144600 : CertTree := (.branch false t177533 [(2,t177534),(8,t177535)])
theorem t144600_ok : checkTreeNode 12 85 12 [1,8,0,4,10,11,7,6,0,3,2] [] [] t144600 = true := by
  dsimp only [t144600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177533_ok,t177534_ok,t177535_ok]
  decide +kernel
def t144599 : CertTree := (.branch false t177530 [(5,t177531),(8,t177532)])
theorem t144599_ok : checkTreeNode 12 85 12 [1,8,11,4,10,0,7,6,0,3,2] [] [] t144599 = true := by
  dsimp only [t144599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177530_ok,t177531_ok,t177532_ok]
  decide +kernel
def t144598 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t144598_ok : checkTreeNode 12 85 12 [1,8,0,4,10,0,7,6,0,3,2] [11] [] t144598 = true := by
  decide +kernel
def t144597 : CertTree := (.conflictDup 2 4 8 10)
theorem t144597_ok : checkTreeNode 12 85 12 [1,8,10,4,0,0,7,6,11,3,2] [] [] t144597 = true := by
  decide +kernel
def t144596 : CertTree := (.conflictDup 1 3 5 7)
theorem t144596_ok : checkTreeNode 12 85 12 [1,8,10,4,0,11,7,6,0,3,2] [] [] t144596 = true := by
  decide +kernel
def t144595 : CertTree := (.branch false t177527 [(5,t177528),(8,t177529)])
theorem t144595_ok : checkTreeNode 12 85 12 [1,8,10,4,11,0,7,6,0,3,2] [] [] t144595 = true := by
  dsimp only [t144595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177527_ok,t177528_ok,t177529_ok]
  decide +kernel
def t144594 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t144594_ok : checkTreeNode 12 85 12 [1,8,10,4,0,0,7,6,0,3,2] [11] [] t144594 = true := by
  decide +kernel
def t144593 : CertTree := (.branch false t177524 [(4,t177525),(8,t177526)])
theorem t144593_ok : checkTreeNode 12 85 12 [1,10,9,4,0,7,8,6,0,3,2] [] [] t144593 = true := by
  dsimp only [t144593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177524_ok,t177525_ok,t177526_ok]
  decide +kernel
def t144592 : CertTree := (.conflictDup 6 8 8 10)
theorem t144592_ok : checkTreeNode 12 85 12 [1,9,0,4,0,7,8,6,11,3,2] [] [] t144592 = true := by
  decide +kernel
def t144591 : CertTree := (.conflictDup 3 5 5 7)
theorem t144591_ok : checkTreeNode 12 85 12 [1,9,0,4,11,7,8,6,0,3,2] [] [] t144591 = true := by
  decide +kernel
def t144590 : CertTree := (.conflictDup 0 3 5 8)
theorem t144590_ok : checkTreeNode 12 85 12 [1,9,11,4,0,7,8,6,0,3,2] [] [] t144590 = true := by
  decide +kernel
def t144589 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t144589_ok : checkTreeNode 12 85 12 [1,9,0,4,0,7,8,6,0,3,2] [11] [] t144589 = true := by
  decide +kernel
def t144588 : CertTree := (.advance 3 5 t177523)
theorem t144588_ok : checkTreeNode 12 85 12 [1,9,0,4,8,7,0,6,11,3,2] [] [] t144588 = true := by
  dsimp only [t144588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177523_ok]
  decide +kernel
def t144587 : CertTree := (.advance 3 5 t177522)
theorem t144587_ok : checkTreeNode 12 85 12 [1,9,0,4,8,7,11,6,0,3,2] [] [] t144587 = true := by
  dsimp only [t144587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177522_ok]
  decide +kernel
def t144586 : CertTree := (.conflictDup 2 4 4 6)
theorem t144586_ok : checkTreeNode 12 85 12 [1,9,11,4,8,7,0,6,0,3,2] [] [] t144586 = true := by
  decide +kernel
def t144585 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t144585_ok : checkTreeNode 12 85 12 [1,9,0,4,8,7,0,6,0,3,2] [11] [] t144585 = true := by
  decide +kernel
def t144584 : CertTree := (.conflictDup 0 4 7 11)
theorem t144584_ok : checkTreeNode 12 85 12 [1,9,8,4,0,7,0,6,11,3,2] [] [] t144584 = true := by
  decide +kernel
def t144583 : CertTree := (.conflictDup 1 3 6 8)
theorem t144583_ok : checkTreeNode 12 85 12 [1,9,8,4,0,7,11,6,0,3,2] [] [] t144583 = true := by
  decide +kernel
def t144582 : CertTree := (.conflictDup 0 3 4 6)
theorem t144582_ok : checkTreeNode 12 85 12 [1,9,8,4,11,7,0,6,0,3,2] [] [] t144582 = true := by
  decide +kernel
def t144581 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t144581_ok : checkTreeNode 12 85 12 [1,9,8,4,0,7,0,6,0,3,2] [11] [] t144581 = true := by
  decide +kernel
def t144580 : CertTree := (.branch false t177519 [(2,t177520),(4,t177521)])
theorem t144580_ok : checkTreeNode 12 85 12 [1,8,0,4,0,7,11,6,10,3,2] [] [] t144580 = true := by
  dsimp only [t144580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177519_ok,t177520_ok,t177521_ok]
  decide +kernel
def t144579 : CertTree := (.conflictDup 3 5 8 11)
theorem t144579_ok : checkTreeNode 12 85 12 [1,8,0,4,11,7,0,6,10,3,2] [] [] t144579 = true := by
  decide +kernel
def t144578 : CertTree := (.conflictDup 2 4 8 11)
theorem t144578_ok : checkTreeNode 12 85 12 [1,8,11,4,0,7,0,6,10,3,2] [] [] t144578 = true := by
  decide +kernel
def t144577 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t144577_ok : checkTreeNode 12 85 12 [1,8,0,4,0,7,0,6,10,3,2] [11] [] t144577 = true := by
  decide +kernel
def t144576 : CertTree := (.conflictDup 6 8 8 11)
theorem t144576_ok : checkTreeNode 12 85 12 [1,8,0,4,0,7,10,6,11,3,2] [] [] t144576 = true := by
  decide +kernel
def t144575 : CertTree := (.branch false t177516 [(2,t177517),(8,t177518)])
theorem t144575_ok : checkTreeNode 12 85 12 [1,8,0,4,11,7,10,6,0,3,2] [] [] t144575 = true := by
  dsimp only [t144575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177516_ok,t177517_ok,t177518_ok]
  decide +kernel
def t144574 : CertTree := (.conflictDup 1 4 5 8)
theorem t144574_ok : checkTreeNode 12 85 12 [1,8,11,4,0,7,10,6,0,3,2] [] [] t144574 = true := by
  decide +kernel
def t144573 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t144573_ok : checkTreeNode 12 85 12 [1,8,0,4,0,7,10,6,0,3,2] [11] [] t144573 = true := by
  decide +kernel
def t144572 : CertTree := (.conflictDup 3 5 8 10)
theorem t144572_ok : checkTreeNode 12 85 12 [1,8,0,4,10,7,0,6,11,3,2] [] [] t144572 = true := by
  decide +kernel
def t144571 : CertTree := (.conflictDup 4 6 6 8)
theorem t144571_ok : checkTreeNode 12 85 12 [1,8,0,4,10,7,11,6,0,3,2] [] [] t144571 = true := by
  decide +kernel
def t144570 : CertTree := (.branch false t177513 [(6,t177514),(8,t177515)])
theorem t144570_ok : checkTreeNode 12 85 12 [1,8,11,4,10,7,0,6,0,3,2] [] [] t144570 = true := by
  dsimp only [t144570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177513_ok,t177514_ok,t177515_ok]
  decide +kernel
def t144569 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t144569_ok : checkTreeNode 12 85 12 [1,8,0,4,10,7,0,6,0,3,2] [11] [] t144569 = true := by
  decide +kernel
def t144568 : CertTree := (.conflictDup 2 4 8 10)
theorem t144568_ok : checkTreeNode 12 85 12 [1,8,10,4,0,7,0,6,11,3,2] [] [] t144568 = true := by
  decide +kernel
def t144567 : CertTree := (.conflictDup 1 3 5 7)
theorem t144567_ok : checkTreeNode 12 85 12 [1,8,10,4,0,7,11,6,0,3,2] [] [] t144567 = true := by
  decide +kernel
def t144566 : CertTree := (.conflictDup 1 3 4 6)
theorem t144566_ok : checkTreeNode 12 85 12 [1,8,10,4,11,7,0,6,0,3,2] [] [] t144566 = true := by
  decide +kernel
def t144565 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t144565_ok : checkTreeNode 12 85 12 [1,8,10,4,0,7,0,6,0,3,2] [11] [] t144565 = true := by
  decide +kernel
def t144564 : CertTree := (.branch false t177509 [(2,t177510),(5,t177511),(8,t177512)])
theorem t144564_ok : checkTreeNode 12 85 12 [1,9,0,4,7,0,8,6,0,3,2] [] [] t144564 = true := by
  dsimp only [t144564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177509_ok,t177510_ok,t177511_ok,t177512_ok]
  decide +kernel
def t144563 : CertTree := (.branch false t177505 [(2,t177506),(6,t177507),(8,t177508)])
theorem t144563_ok : checkTreeNode 12 85 12 [1,9,0,4,7,8,0,6,0,3,2] [] [] t144563 = true := by
  dsimp only [t144563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177505_ok,t177506_ok,t177507_ok,t177508_ok]
  decide +kernel
def t144562 : CertTree := (.branch false t177501 [(2,t177502),(5,t177503),(6,t177504)])
theorem t144562_ok : checkTreeNode 12 85 12 [1,8,0,4,7,0,0,6,10,3,2] [] [] t144562 = true := by
  dsimp only [t144562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177501_ok,t177502_ok,t177503_ok,t177504_ok]
  decide +kernel
def t144561 : CertTree := (.branch false t177497 [(2,t177498),(5,t177499),(8,t177500)])
theorem t144561_ok : checkTreeNode 12 85 12 [1,8,0,4,7,0,10,6,0,3,2] [] [] t144561 = true := by
  dsimp only [t144561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177497_ok,t177498_ok,t177499_ok,t177500_ok]
  decide +kernel
def t144560 : CertTree := (.branch false t177493 [(2,t177494),(6,t177495),(8,t177496)])
theorem t144560_ok : checkTreeNode 12 85 12 [1,8,0,4,7,10,0,6,0,3,2] [] [] t144560 = true := by
  dsimp only [t144560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177493_ok,t177494_ok,t177495_ok,t177496_ok]
  decide +kernel
def t105461 : CertTree := (.branch false t144614 [(2,t144615),(4,t144616),(8,t144617)])
theorem t105461_ok : checkTreeNode 12 85 11 [1,9,0,4,0,8,7,6,0,3,2] [] [] t105461 = true := by
  dsimp only [t105461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144614_ok,t144615_ok,t144616_ok,t144617_ok]
  decide +kernel
def t105460 : CertTree := (.branch false t144610 [(2,t144611),(5,t144612),(8,t144613)])
theorem t105460_ok : checkTreeNode 12 85 11 [1,9,0,4,8,0,7,6,0,3,2] [] [] t105460 = true := by
  dsimp only [t105460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144610_ok,t144611_ok,t144612_ok,t144613_ok]
  decide +kernel
def t105459 : CertTree := (.conflictDup 6 8 8 10)
theorem t105459_ok : checkTreeNode 12 85 11 [1,0,8,4,0,9,7,6,10,3,2] [] [] t105459 = true := by
  decide +kernel
def t105458 : CertTree := (.conflictDup 2 5 5 8)
theorem t105458_ok : checkTreeNode 12 85 11 [1,0,8,4,10,9,7,6,0,3,2] [] [] t105458 = true := by
  decide +kernel
def t105457 : CertTree := (.conflictDup 1 4 5 8)
theorem t105457_ok : checkTreeNode 12 85 11 [1,10,8,4,0,9,7,6,0,3,2] [] [] t105457 = true := by
  decide +kernel
def t105456 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105456_ok : checkTreeNode 12 85 11 [1,0,8,4,0,9,7,6,0,3,2] [10] [] t105456 = true := by
  decide +kernel
def t105455 : CertTree := (.branch false t144606 [(4,t144607),(5,t144608),(8,t144609)])
theorem t105455_ok : checkTreeNode 12 85 11 [1,9,8,4,0,0,7,6,0,3,2] [] [] t105455 = true := by
  dsimp only [t105455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144606_ok,t144607_ok,t144608_ok,t144609_ok]
  decide +kernel
def t105454 : CertTree := (.conflictDup 6 8 8 10)
theorem t105454_ok : checkTreeNode 12 85 11 [1,8,0,4,0,0,7,6,10,3,2] [] [] t105454 = true := by
  decide +kernel
def t105453 : CertTree := (.branch false t144602 [(2,t144603),(4,t144604),(8,t144605)])
theorem t105453_ok : checkTreeNode 12 85 11 [1,8,0,4,0,10,7,6,0,3,2] [] [] t105453 = true := by
  dsimp only [t105453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144602_ok,t144603_ok,t144604_ok,t144605_ok]
  decide +kernel
def t105452 : CertTree := (.branch false t144598 [(2,t144599),(5,t144600),(8,t144601)])
theorem t105452_ok : checkTreeNode 12 85 11 [1,8,0,4,10,0,7,6,0,3,2] [] [] t105452 = true := by
  dsimp only [t105452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144598_ok,t144599_ok,t144600_ok,t144601_ok]
  decide +kernel
def t105451 : CertTree := (.branch false t144594 [(4,t144595),(5,t144596),(8,t144597)])
theorem t105451_ok : checkTreeNode 12 85 11 [1,8,10,4,0,0,7,6,0,3,2] [] [] t105451 = true := by
  dsimp only [t105451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144594_ok,t144595_ok,t144596_ok,t144597_ok]
  decide +kernel
def t105450 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105450_ok : checkTreeNode 12 85 11 [1,8,0,4,0,0,7,6,0,3,2] [10] [] t105450 = true := by
  decide +kernel
def t105449 : CertTree := (.conflictDup 5 7 8 11)
theorem t105449_ok : checkTreeNode 12 85 11 [1,0,9,4,0,7,8,6,10,3,2] [] [] t105449 = true := by
  decide +kernel
def t105448 : CertTree := (.conflictDup 3 5 6 8)
theorem t105448_ok : checkTreeNode 12 85 11 [1,0,9,4,10,7,8,6,0,3,2] [] [] t105448 = true := by
  decide +kernel
def t105447 : CertTree := (.advance 0 2 t144593)
theorem t105447_ok : checkTreeNode 12 85 11 [1,10,9,4,0,7,8,6,0,3,2] [] [] t105447 = true := by
  dsimp only [t105447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144593_ok]
  decide +kernel
def t105446 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105446_ok : checkTreeNode 12 85 11 [1,0,9,4,0,7,8,6,0,3,2] [10] [] t105446 = true := by
  decide +kernel
def t105445 : CertTree := (.branch false t144589 [(2,t144590),(4,t144591),(8,t144592)])
theorem t105445_ok : checkTreeNode 12 85 11 [1,9,0,4,0,7,8,6,0,3,2] [] [] t105445 = true := by
  dsimp only [t105445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144589_ok,t144590_ok,t144591_ok,t144592_ok]
  decide +kernel
def t105444 : CertTree := (.branch false t144585 [(2,t144586),(6,t144587),(8,t144588)])
theorem t105444_ok : checkTreeNode 12 85 11 [1,9,0,4,8,7,0,6,0,3,2] [] [] t105444 = true := by
  dsimp only [t105444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144585_ok,t144586_ok,t144587_ok,t144588_ok]
  decide +kernel
def t105443 : CertTree := (.conflictDup 6 8 8 11)
theorem t105443_ok : checkTreeNode 12 85 11 [1,0,8,4,0,7,9,6,10,3,2] [] [] t105443 = true := by
  decide +kernel
def t105442 : CertTree := (.conflictDup 2 5 5 8)
theorem t105442_ok : checkTreeNode 12 85 11 [1,0,8,4,10,7,9,6,0,3,2] [] [] t105442 = true := by
  decide +kernel
def t105441 : CertTree := (.conflictDup 1 4 5 8)
theorem t105441_ok : checkTreeNode 12 85 11 [1,10,8,4,0,7,9,6,0,3,2] [] [] t105441 = true := by
  decide +kernel
def t105440 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105440_ok : checkTreeNode 12 85 11 [1,0,8,4,0,7,9,6,0,3,2] [10] [] t105440 = true := by
  decide +kernel
def t105439 : CertTree := (.branch false t144581 [(4,t144582),(6,t144583),(8,t144584)])
theorem t105439_ok : checkTreeNode 12 85 11 [1,9,8,4,0,7,0,6,0,3,2] [] [] t105439 = true := by
  dsimp only [t105439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144581_ok,t144582_ok,t144583_ok,t144584_ok]
  decide +kernel
def t105438 : CertTree := (.branch false t144577 [(2,t144578),(4,t144579),(6,t144580)])
theorem t105438_ok : checkTreeNode 12 85 11 [1,8,0,4,0,7,0,6,10,3,2] [] [] t105438 = true := by
  dsimp only [t105438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144577_ok,t144578_ok,t144579_ok,t144580_ok]
  decide +kernel
def t105437 : CertTree := (.branch false t144573 [(2,t144574),(4,t144575),(8,t144576)])
theorem t105437_ok : checkTreeNode 12 85 11 [1,8,0,4,0,7,10,6,0,3,2] [] [] t105437 = true := by
  dsimp only [t105437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144573_ok,t144574_ok,t144575_ok,t144576_ok]
  decide +kernel
def t105436 : CertTree := (.branch false t144569 [(2,t144570),(6,t144571),(8,t144572)])
theorem t105436_ok : checkTreeNode 12 85 11 [1,8,0,4,10,7,0,6,0,3,2] [] [] t105436 = true := by
  dsimp only [t105436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144569_ok,t144570_ok,t144571_ok,t144572_ok]
  decide +kernel
def t105435 : CertTree := (.branch false t144565 [(4,t144566),(6,t144567),(8,t144568)])
theorem t105435_ok : checkTreeNode 12 85 11 [1,8,10,4,0,7,0,6,0,3,2] [] [] t105435 = true := by
  dsimp only [t105435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144565_ok,t144566_ok,t144567_ok,t144568_ok]
  decide +kernel
def t105434 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105434_ok : checkTreeNode 12 85 11 [1,8,0,4,0,7,0,6,0,3,2] [10] [] t105434 = true := by
  decide +kernel
def t105433 : CertTree := (.advance 3 5 t144564)
theorem t105433_ok : checkTreeNode 12 85 11 [1,9,0,4,7,0,8,6,0,3,2] [] [] t105433 = true := by
  dsimp only [t105433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144564_ok]
  decide +kernel
def t105432 : CertTree := (.advance 3 5 t144563)
theorem t105432_ok : checkTreeNode 12 85 11 [1,9,0,4,7,8,0,6,0,3,2] [] [] t105432 = true := by
  dsimp only [t105432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144563_ok]
  decide +kernel
def t105431 : CertTree := (.advance 3 5 t144562)
theorem t105431_ok : checkTreeNode 12 85 11 [1,8,0,4,7,0,0,6,10,3,2] [] [] t105431 = true := by
  dsimp only [t105431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144562_ok]
  decide +kernel
def t105430 : CertTree := (.advance 3 5 t144561)
theorem t105430_ok : checkTreeNode 12 85 11 [1,8,0,4,7,0,10,6,0,3,2] [] [] t105430 = true := by
  dsimp only [t105430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144561_ok]
  decide +kernel
def t105429 : CertTree := (.advance 3 5 t144560)
theorem t105429_ok : checkTreeNode 12 85 11 [1,8,0,4,7,10,0,6,0,3,2] [] [] t105429 = true := by
  dsimp only [t105429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144560_ok]
  decide +kernel
def t105428 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t105428_ok : checkTreeNode 12 85 11 [1,8,10,4,7,0,0,6,0,3,2] [] [] t105428 = true := by
  decide +kernel
def t105427 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t105427_ok : checkTreeNode 12 85 11 [1,8,0,4,7,0,0,6,0,3,2] [10] [] t105427 = true := by
  decide +kernel
def t67648 : CertTree := (.conflictDup 5 7 7 9)
theorem t67648_ok : checkTreeNode 12 85 10 [1,0,0,4,0,8,7,6,9,3,2] [] [] t67648 = true := by
  decide +kernel
def t67647 : CertTree := (.conflictDup 3 5 6 8)
theorem t67647_ok : checkTreeNode 12 85 10 [1,0,0,4,9,8,7,6,0,3,2] [] [] t67647 = true := by
  decide +kernel
def t67646 : CertTree := (.conflictDup 2 4 6 8)
theorem t67646_ok : checkTreeNode 12 85 10 [1,0,9,4,0,8,7,6,0,3,2] [] [] t67646 = true := by
  decide +kernel
def t67645 : CertTree := (.advance 0 2 t105461)
theorem t67645_ok : checkTreeNode 12 85 10 [1,9,0,4,0,8,7,6,0,3,2] [] [] t67645 = true := by
  dsimp only [t67645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105461_ok]
  decide +kernel
def t67644 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t67644_ok : checkTreeNode 12 85 10 [1,0,0,4,0,8,7,6,0,3,2] [9] [] t67644 = true := by
  decide +kernel
def t67643 : CertTree := (.conflictDup 3 5 8 10)
theorem t67643_ok : checkTreeNode 12 85 10 [1,0,0,4,8,0,7,6,9,3,2] [] [] t67643 = true := by
  decide +kernel
def t67642 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882),(1,p 0xa1082)] [])
theorem t67642_ok : checkTreeNode 12 85 10 [1,0,0,4,8,9,7,6,0,3,2] [] [] t67642 = true := by
  decide +kernel
def t67641 : CertTree := (.conflictDup 2 4 6 8)
theorem t67641_ok : checkTreeNode 12 85 10 [1,0,9,4,8,0,7,6,0,3,2] [] [] t67641 = true := by
  decide +kernel
def t67640 : CertTree := (.advance 0 2 t105460)
theorem t67640_ok : checkTreeNode 12 85 10 [1,9,0,4,8,0,7,6,0,3,2] [] [] t67640 = true := by
  dsimp only [t67640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105460_ok]
  decide +kernel
def t67639 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873106962882),(1,p 0xb96940949c88e62863105922082),(2,p 0x5cb4a088e62863104922082),(3,p 0x5a523c631438e1882),(1,p 0x18c60a1082)] [])
theorem t67639_ok : checkTreeNode 12 85 10 [1,0,0,4,8,0,7,6,0,3,2] [9] [] t67639 = true := by
  decide +kernel
def t67638 : CertTree := (.conflictDup 2 4 8 10)
theorem t67638_ok : checkTreeNode 12 85 10 [1,0,8,4,0,0,7,6,9,3,2] [] [] t67638 = true := by
  decide +kernel
def t67637 : CertTree := (.branch false t105456 [(1,t105457),(4,t105458),(8,t105459)])
theorem t67637_ok : checkTreeNode 12 85 10 [1,0,8,4,0,9,7,6,0,3,2] [] [] t67637 = true := by
  dsimp only [t67637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105456_ok,t105457_ok,t105458_ok,t105459_ok]
  decide +kernel
def t67636 : CertTree := (.conflictDup 3 5 6 8)
theorem t67636_ok : checkTreeNode 12 85 10 [1,0,8,4,9,0,7,6,0,3,2] [] [] t67636 = true := by
  decide +kernel
def t67635 : CertTree := (.advance 0 2 t105455)
theorem t67635_ok : checkTreeNode 12 85 10 [1,9,8,4,0,0,7,6,0,3,2] [] [] t67635 = true := by
  dsimp only [t67635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105455_ok]
  decide +kernel
def t67634 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t67634_ok : checkTreeNode 12 85 10 [1,0,8,4,0,0,7,6,0,3,2] [9] [] t67634 = true := by
  decide +kernel
def t67633 : CertTree := (.branch false t105450 [(2,t105451),(4,t105452),(5,t105453),(8,t105454)])
theorem t67633_ok : checkTreeNode 12 85 10 [1,8,0,4,0,0,7,6,0,3,2] [] [] t67633 = true := by
  dsimp only [t67633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105450_ok,t105451_ok,t105452_ok,t105453_ok,t105454_ok]
  decide +kernel
def t67632 : CertTree := (.conflictDup 6 8 8 11)
theorem t67632_ok : checkTreeNode 12 85 10 [1,0,0,4,0,7,8,6,9,3,2] [] [] t67632 = true := by
  decide +kernel
def t67631 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882),(1,p 0xa1082)] [])
theorem t67631_ok : checkTreeNode 12 85 10 [1,0,0,4,9,7,8,6,0,3,2] [] [] t67631 = true := by
  decide +kernel
def t67630 : CertTree := (.branch false t105446 [(1,t105447),(4,t105448),(8,t105449)])
theorem t67630_ok : checkTreeNode 12 85 10 [1,0,9,4,0,7,8,6,0,3,2] [] [] t67630 = true := by
  dsimp only [t67630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105446_ok,t105447_ok,t105448_ok,t105449_ok]
  decide +kernel
def t67629 : CertTree := (.advance 0 2 t105445)
theorem t67629_ok : checkTreeNode 12 85 10 [1,9,0,4,0,7,8,6,0,3,2] [] [] t67629 = true := by
  dsimp only [t67629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105445_ok]
  decide +kernel
def t67628 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t67628_ok : checkTreeNode 12 85 10 [1,0,0,4,0,7,8,6,0,3,2] [9] [] t67628 = true := by
  decide +kernel
def t67627 : CertTree := (.conflictDup 3 5 8 10)
theorem t67627_ok : checkTreeNode 12 85 10 [1,0,0,4,8,7,0,6,9,3,2] [] [] t67627 = true := by
  decide +kernel
def t67626 : CertTree := (.conflictDup 4 6 6 8)
theorem t67626_ok : checkTreeNode 12 85 10 [1,0,0,4,8,7,9,6,0,3,2] [] [] t67626 = true := by
  decide +kernel
def t67625 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67625_ok : checkTreeNode 12 85 10 [1,0,9,4,8,7,0,6,0,3,2] [] [] t67625 = true := by
  decide +kernel
def t67624 : CertTree := (.advance 0 2 t105444)
theorem t67624_ok : checkTreeNode 12 85 10 [1,9,0,4,8,7,0,6,0,3,2] [] [] t67624 = true := by
  dsimp only [t67624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105444_ok]
  decide +kernel
def t67623 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t67623_ok : checkTreeNode 12 85 10 [1,0,0,4,8,7,0,6,0,3,2] [9] [] t67623 = true := by
  decide +kernel
def t67622 : CertTree := (.conflictDup 2 4 8 10)
theorem t67622_ok : checkTreeNode 12 85 10 [1,0,8,4,0,7,0,6,9,3,2] [] [] t67622 = true := by
  decide +kernel
def t67621 : CertTree := (.branch false t105440 [(1,t105441),(4,t105442),(8,t105443)])
theorem t67621_ok : checkTreeNode 12 85 10 [1,0,8,4,0,7,9,6,0,3,2] [] [] t67621 = true := by
  dsimp only [t67621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105440_ok,t105441_ok,t105442_ok,t105443_ok]
  decide +kernel
def t67620 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67620_ok : checkTreeNode 12 85 10 [1,0,8,4,9,7,0,6,0,3,2] [] [] t67620 = true := by
  decide +kernel
def t67619 : CertTree := (.advance 0 2 t105439)
theorem t67619_ok : checkTreeNode 12 85 10 [1,9,8,4,0,7,0,6,0,3,2] [] [] t67619 = true := by
  dsimp only [t67619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105439_ok]
  decide +kernel
def t67618 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67618_ok : checkTreeNode 12 85 10 [1,0,8,4,0,7,0,6,0,3,2] [9] [] t67618 = true := by
  decide +kernel
def t67617 : CertTree := (.branch false t105434 [(2,t105435),(4,t105436),(6,t105437),(8,t105438)])
theorem t67617_ok : checkTreeNode 12 85 10 [1,8,0,4,0,7,0,6,0,3,2] [] [] t67617 = true := by
  dsimp only [t67617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105434_ok,t105435_ok,t105436_ok,t105437_ok,t105438_ok]
  decide +kernel
def t67616 : CertTree := (.conflictDup 6 8 8 11)
theorem t67616_ok : checkTreeNode 12 85 10 [1,0,0,4,7,0,8,6,9,3,2] [] [] t67616 = true := by
  decide +kernel
def t67615 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882),(1,p 0xa1082)] [])
theorem t67615_ok : checkTreeNode 12 85 10 [1,0,0,4,7,9,8,6,0,3,2] [] [] t67615 = true := by
  decide +kernel
def t67614 : CertTree := (.dual 10000 [(185,p 0x5cb4a05a4e44831441881cc3162882),(926,p 0x5cb4a05a4e447314398818c3162882),(556,p 0x18c60a1082)] [])
theorem t67614_ok : checkTreeNode 12 85 10 [1,0,9,4,7,0,8,6,0,3,2] [] [] t67614 = true := by
  decide +kernel
def t67613 : CertTree := (.advance 0 2 t105433)
theorem t67613_ok : checkTreeNode 12 85 10 [1,9,0,4,7,0,8,6,0,3,2] [] [] t67613 = true := by
  dsimp only [t67613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105433_ok]
  decide +kernel
def t67612 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873106962882),(1,p 0xb96940949c88e62863105922082),(2,p 0x5cb4a088e62863104922082),(3,p 0x5a523c631438e1882),(1,p 0x18c60a1082)] [])
theorem t67612_ok : checkTreeNode 12 85 10 [1,0,0,4,7,0,8,6,0,3,2] [9] [] t67612 = true := by
  decide +kernel
def t67611 : CertTree := (.conflictDup 4 6 7 9)
theorem t67611_ok : checkTreeNode 12 85 10 [1,0,0,4,7,8,0,6,9,3,2] [] [] t67611 = true := by
  decide +kernel
def t67610 : CertTree := (.conflictDup 4 6 6 8)
theorem t67610_ok : checkTreeNode 12 85 10 [1,0,0,4,7,8,9,6,0,3,2] [] [] t67610 = true := by
  decide +kernel
def t67609 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67609_ok : checkTreeNode 12 85 10 [1,0,9,4,7,8,0,6,0,3,2] [] [] t67609 = true := by
  decide +kernel
def t67608 : CertTree := (.advance 0 2 t105432)
theorem t67608_ok : checkTreeNode 12 85 10 [1,9,0,4,7,8,0,6,0,3,2] [] [] t67608 = true := by
  dsimp only [t67608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105432_ok]
  decide +kernel
def t67607 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t67607_ok : checkTreeNode 12 85 10 [1,0,0,4,7,8,0,6,0,3,2] [9] [] t67607 = true := by
  decide +kernel
def t67606 : CertTree := (.branch false t105427 [(2,t105428),(5,t105429),(6,t105430),(8,t105431)])
theorem t67606_ok : checkTreeNode 12 85 10 [1,8,0,4,7,0,0,6,0,3,2] [] [] t67606 = true := by
  dsimp only [t67606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105427_ok,t105428_ok,t105429_ok,t105430_ok,t105431_ok]
  decide +kernel
def t36375 : CertTree := (.conflictDup 6 8 8 11)
theorem t36375_ok : checkTreeNode 12 85 9 [1,0,0,4,0,0,7,6,8,3,2] [] [] t36375 = true := by
  decide +kernel
def t36374 : CertTree := (.branch false t67644 [(1,t67645),(2,t67646),(4,t67647),(8,t67648)])
theorem t36374_ok : checkTreeNode 12 85 9 [1,0,0,4,0,8,7,6,0,3,2] [] [] t36374 = true := by
  dsimp only [t36374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67644_ok,t67645_ok,t67646_ok,t67647_ok,t67648_ok]
  decide +kernel
def t36373 : CertTree := (.branch false t67639 [(1,t67640),(2,t67641),(5,t67642),(8,t67643)])
theorem t36373_ok : checkTreeNode 12 85 9 [1,0,0,4,8,0,7,6,0,3,2] [] [] t36373 = true := by
  dsimp only [t36373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67639_ok,t67640_ok,t67641_ok,t67642_ok,t67643_ok]
  decide +kernel
def t36372 : CertTree := (.branch false t67634 [(1,t67635),(4,t67636),(5,t67637),(8,t67638)])
theorem t36372_ok : checkTreeNode 12 85 9 [1,0,8,4,0,0,7,6,0,3,2] [] [] t36372 = true := by
  dsimp only [t36372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67634_ok,t67635_ok,t67636_ok,t67637_ok,t67638_ok]
  decide +kernel
def t36371 : CertTree := (.advance 0 2 t67633)
theorem t36371_ok : checkTreeNode 12 85 9 [1,8,0,4,0,0,7,6,0,3,2] [] [] t36371 = true := by
  dsimp only [t36371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67633_ok]
  decide +kernel
def t36370 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t36370_ok : checkTreeNode 12 85 9 [1,0,0,4,0,0,7,6,0,3,2] [8] [] t36370 = true := by
  decide +kernel
def t36369 : CertTree := (.dual 8 [(1,p 0x2641cc3462904922082),(1,p 0x2239cc34629048a1082)] [])
theorem t36369_ok : checkTreeNode 12 85 9 [1,0,0,4,0,7,0,6,8,3,2] [] [] t36369 = true := by
  decide +kernel
def t36368 : CertTree := (.branch false t67628 [(1,t67629),(2,t67630),(4,t67631),(8,t67632)])
theorem t36368_ok : checkTreeNode 12 85 9 [1,0,0,4,0,7,8,6,0,3,2] [] [] t36368 = true := by
  dsimp only [t36368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67628_ok,t67629_ok,t67630_ok,t67631_ok,t67632_ok]
  decide +kernel
def t36367 : CertTree := (.branch false t67623 [(1,t67624),(2,t67625),(6,t67626),(8,t67627)])
theorem t36367_ok : checkTreeNode 12 85 9 [1,0,0,4,8,7,0,6,0,3,2] [] [] t36367 = true := by
  dsimp only [t36367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67623_ok,t67624_ok,t67625_ok,t67626_ok,t67627_ok]
  decide +kernel
def t36366 : CertTree := (.branch false t67618 [(1,t67619),(4,t67620),(6,t67621),(8,t67622)])
theorem t36366_ok : checkTreeNode 12 85 9 [1,0,8,4,0,7,0,6,0,3,2] [] [] t36366 = true := by
  dsimp only [t36366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67618_ok,t67619_ok,t67620_ok,t67621_ok,t67622_ok]
  decide +kernel
def t36365 : CertTree := (.advance 0 2 t67617)
theorem t36365_ok : checkTreeNode 12 85 9 [1,8,0,4,0,7,0,6,0,3,2] [] [] t36365 = true := by
  dsimp only [t36365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67617_ok]
  decide +kernel
def t36364 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t36364_ok : checkTreeNode 12 85 9 [1,0,0,4,0,7,0,6,0,3,2] [8] [] t36364 = true := by
  decide +kernel
def t36363 : CertTree := (.conflictDup 3 5 8 10)
theorem t36363_ok : checkTreeNode 12 85 9 [1,0,0,4,7,0,0,6,8,3,2] [] [] t36363 = true := by
  decide +kernel
def t36362 : CertTree := (.branch false t67612 [(1,t67613),(2,t67614),(5,t67615),(8,t67616)])
theorem t36362_ok : checkTreeNode 12 85 9 [1,0,0,4,7,0,8,6,0,3,2] [] [] t36362 = true := by
  dsimp only [t36362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67612_ok,t67613_ok,t67614_ok,t67615_ok,t67616_ok]
  decide +kernel
def t36361 : CertTree := (.branch false t67607 [(1,t67608),(2,t67609),(6,t67610),(8,t67611)])
theorem t36361_ok : checkTreeNode 12 85 9 [1,0,0,4,7,8,0,6,0,3,2] [] [] t36361 = true := by
  dsimp only [t36361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67607_ok,t67608_ok,t67609_ok,t67610_ok,t67611_ok]
  decide +kernel
def t36360 : CertTree := (.dual 10001 [(313,p 0xb969417448314398818c3162882),(312,p 0xb969417447314398818c3162882),(312,p 0xb969415447314398818c3162882),(1,p 0xb969411447314398818c3162882),(312,p 0xb969411447314318818c3162882)] [])
theorem t36360_ok : checkTreeNode 12 85 9 [1,0,8,4,7,0,0,6,0,3,2] [] [] t36360 = true := by
  decide +kernel
def t36359 : CertTree := (.advance 0 2 t67606)
theorem t36359_ok : checkTreeNode 12 85 9 [1,8,0,4,7,0,0,6,0,3,2] [] [] t36359 = true := by
  dsimp only [t36359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67606_ok]
  decide +kernel
def t36358 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t36358_ok : checkTreeNode 12 85 9 [1,0,0,4,7,0,0,6,0,3,2] [8] [] t36358 = true := by
  decide +kernel
def t18473 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t18473_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,6,0,0,3,2] [7] [] t18473 = true := by
  decide +kernel
def t18443 : CertTree := (.dual 25 [(1,p 0x5d13c62905922082),(1,p 0x4d13c62905922082),(1,p 0x4d13462905922082),(2,p 0x44f34629048a1082)] [])
theorem t18443_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,0,6,7,3,2] [] [] t18443 = true := by
  decide +kernel
def t18442 : CertTree := (.branch false t36370 [(1,t36371),(2,t36372),(4,t36373),(5,t36374),(8,t36375)])
theorem t18442_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,7,6,0,3,2] [] [] t18442 = true := by
  dsimp only [t18442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36370_ok,t36371_ok,t36372_ok,t36373_ok,t36374_ok,t36375_ok]
  decide +kernel
def t18441 : CertTree := (.branch false t36364 [(1,t36365),(2,t36366),(4,t36367),(6,t36368),(8,t36369)])
theorem t18441_ok : checkTreeNode 12 85 8 [1,0,0,4,0,7,0,6,0,3,2] [] [] t18441 = true := by
  dsimp only [t18441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36364_ok,t36365_ok,t36366_ok,t36367_ok,t36368_ok,t36369_ok]
  decide +kernel
def t18440 : CertTree := (.branch false t36358 [(1,t36359),(2,t36360),(5,t36361),(6,t36362),(8,t36363)])
theorem t18440_ok : checkTreeNode 12 85 8 [1,0,0,4,7,0,0,6,0,3,2] [] [] t18440 = true := by
  dsimp only [t18440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36358_ok,t36359_ok,t36360_ok,t36361_ok,t36362_ok,t36363_ok]
  decide +kernel
end Pure12L85
