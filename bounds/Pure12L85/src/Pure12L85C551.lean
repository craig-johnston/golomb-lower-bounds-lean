import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210410 : CertTree := (.conflictDup 1 4 7 11)
theorem t210410_ok : checkTreeNode 12 85 17 [1,8,16,6,4,11,7,13,12,2,3] [] [] t210410 = true := by
  decide +kernel
def t210409 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210409_ok : checkTreeNode 12 85 17 [1,8,0,6,4,11,7,13,12,2,3] [16] [] t210409 = true := by
  decide +kernel
def t208856 : CertTree := (.branch false t210409 [(2,t210410)])
theorem t208856_ok : checkTreeNode 12 85 16 [1,8,0,6,4,11,7,13,12,2,3] [] [] t208856 = true := by
  dsimp only [t208856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210409_ok,t210410_ok]
  decide +kernel
def t208855 : CertTree := (.conflictDup 2 5 7 11)
theorem t208855_ok : checkTreeNode 12 85 16 [1,7,15,6,4,14,12,9,11,2,3] [] [] t208855 = true := by
  decide +kernel
def t208854 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208854_ok : checkTreeNode 12 85 16 [1,7,0,6,4,14,12,9,11,2,3] [15] [] t208854 = true := by
  decide +kernel
def t203682 : CertTree := (.conflictDup 4 6 7 9)
theorem t203682_ok : checkTreeNode 12 85 15 [1,8,0,6,4,14,12,7,11,2,3] [] [] t203682 = true := by
  decide +kernel
def t203681 : CertTree := (.conflictDup 0 3 7 11)
theorem t203681_ok : checkTreeNode 12 85 15 [1,8,14,6,4,0,12,7,11,2,3] [] [] t203681 = true := by
  decide +kernel
def t203680 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t203680_ok : checkTreeNode 12 85 15 [1,8,0,6,4,0,12,7,11,2,3] [14] [] t203680 = true := by
  decide +kernel
def t203679 : CertTree := (.conflictDup 4 7 7 10)
theorem t203679_ok : checkTreeNode 12 85 15 [1,8,0,6,4,14,7,12,11,2,3] [] [] t203679 = true := by
  decide +kernel
def t203678 : CertTree := (.conflictDup 1 4 7 11)
theorem t203678_ok : checkTreeNode 12 85 15 [1,8,14,6,4,0,7,12,11,2,3] [] [] t203678 = true := by
  decide +kernel
def t203677 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t203677_ok : checkTreeNode 12 85 15 [1,8,0,6,4,0,7,12,11,2,3] [14] [] t203677 = true := by
  decide +kernel
def t203676 : CertTree := (.conflictDup 1 5 7 11)
theorem t203676_ok : checkTreeNode 12 85 15 [1,8,12,6,4,0,7,14,11,2,3] [] [] t203676 = true := by
  decide +kernel
def t203675 : CertTree := (.conflictDup 0 3 5 7)
theorem t203675_ok : checkTreeNode 12 85 15 [1,8,12,6,4,14,7,0,11,2,3] [] [] t203675 = true := by
  decide +kernel
def t203674 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t203674_ok : checkTreeNode 12 85 15 [1,8,12,6,4,0,7,0,11,2,3] [14] [] t203674 = true := by
  decide +kernel
def t203673 : CertTree := (.advance 4 6 t208856)
theorem t203673_ok : checkTreeNode 12 85 15 [1,8,0,6,4,11,7,13,12,2,3] [] [] t203673 = true := by
  dsimp only [t203673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208856_ok]
  decide +kernel
def t203672 : CertTree := (.branch false t208854 [(2,t208855)])
theorem t203672_ok : checkTreeNode 12 85 15 [1,7,0,6,4,14,12,9,11,2,3] [] [] t203672 = true := by
  dsimp only [t203672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208854_ok,t208855_ok]
  decide +kernel
def t203671 : CertTree := (.conflictDup 0 3 7 10)
theorem t203671_ok : checkTreeNode 12 85 15 [1,7,14,6,4,0,12,9,11,2,3] [] [] t203671 = true := by
  decide +kernel
def t203670 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t203670_ok : checkTreeNode 12 85 15 [1,7,0,6,4,0,12,9,11,2,3] [14] [] t203670 = true := by
  decide +kernel
def t203669 : CertTree := (.conflictDup 5 7 7 9)
theorem t203669_ok : checkTreeNode 12 85 15 [1,7,0,6,4,14,9,12,11,2,3] [] [] t203669 = true := by
  decide +kernel
def t203668 : CertTree := (.conflictDup 0 4 7 11)
theorem t203668_ok : checkTreeNode 12 85 15 [1,7,14,6,4,0,9,12,11,2,3] [] [] t203668 = true := by
  decide +kernel
def t203667 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t203667_ok : checkTreeNode 12 85 15 [1,7,0,6,4,0,9,12,11,2,3] [14] [] t203667 = true := by
  decide +kernel
def t203666 : CertTree := (.conflictDup 2 5 7 9)
theorem t203666_ok : checkTreeNode 12 85 15 [1,7,14,6,4,12,9,11,13,2,3] [] [] t203666 = true := by
  decide +kernel
def t203665 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t203665_ok : checkTreeNode 12 85 15 [1,7,0,6,4,12,9,11,13,2,3] [14] [] t203665 = true := by
  decide +kernel
def t203664 : CertTree := (.conflictDup 3 6 8 11)
theorem t203664_ok : checkTreeNode 12 85 15 [1,7,0,6,4,9,12,11,14,2,3] [] [] t203664 = true := by
  decide +kernel
def t203663 : CertTree := (.conflictDup 0 5 5 8)
theorem t203663_ok : checkTreeNode 12 85 15 [1,7,14,6,4,9,12,11,0,2,3] [] [] t203663 = true := by
  decide +kernel
def t203662 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203662_ok : checkTreeNode 12 85 15 [1,7,0,6,4,9,12,11,0,2,3] [14] [] t203662 = true := by
  decide +kernel
def t203661 : CertTree := (.conflictDup 3 6 8 11)
theorem t203661_ok : checkTreeNode 12 85 15 [1,7,0,6,4,9,11,12,14,2,3] [] [] t203661 = true := by
  decide +kernel
def t203660 : CertTree := (.conflictDup 0 5 5 8)
theorem t203660_ok : checkTreeNode 12 85 15 [1,7,14,6,4,9,11,12,0,2,3] [] [] t203660 = true := by
  decide +kernel
def t203659 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203659_ok : checkTreeNode 12 85 15 [1,7,0,6,4,9,11,12,0,2,3] [14] [] t203659 = true := by
  decide +kernel
def t191324 : CertTree := (.branch false t203680 [(2,t203681),(5,t203682)])
theorem t191324_ok : checkTreeNode 12 85 14 [1,8,0,6,4,0,12,7,11,2,3] [] [] t191324 = true := by
  dsimp only [t191324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203680_ok,t203681_ok,t203682_ok]
  decide +kernel
def t191323 : CertTree := (.conflictDup 4 6 8 11)
theorem t191323_ok : checkTreeNode 12 85 14 [1,8,0,6,4,13,11,7,12,2,3] [] [] t191323 = true := by
  decide +kernel
def t191322 : CertTree := (.conflictDup 1 3 7 10)
theorem t191322_ok : checkTreeNode 12 85 14 [1,8,13,6,4,0,11,7,12,2,3] [] [] t191322 = true := by
  decide +kernel
def t191321 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t191321_ok : checkTreeNode 12 85 14 [1,8,0,6,4,0,11,7,12,2,3] [13] [] t191321 = true := by
  decide +kernel
def t191320 : CertTree := (.conflictDup 6 8 8 11)
theorem t191320_ok : checkTreeNode 12 85 14 [1,8,0,6,4,12,11,7,13,2,3] [] [] t191320 = true := by
  decide +kernel
def t191319 : CertTree := (.conflictDup 2 5 5 7)
theorem t191319_ok : checkTreeNode 12 85 14 [1,8,13,6,4,12,11,7,0,2,3] [] [] t191319 = true := by
  decide +kernel
def t191318 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191318_ok : checkTreeNode 12 85 14 [1,8,0,6,4,12,11,7,0,2,3] [13] [] t191318 = true := by
  decide +kernel
def t191317 : CertTree := (.conflictDup 4 6 8 10)
theorem t191317_ok : checkTreeNode 12 85 14 [1,8,0,6,4,11,12,7,13,2,3] [] [] t191317 = true := by
  decide +kernel
def t191316 : CertTree := (.conflictDup 2 4 6 8)
theorem t191316_ok : checkTreeNode 12 85 14 [1,8,13,6,4,11,12,7,0,2,3] [] [] t191316 = true := by
  decide +kernel
def t191315 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191315_ok : checkTreeNode 12 85 14 [1,8,0,6,4,11,12,7,0,2,3] [13] [] t191315 = true := by
  decide +kernel
def t191314 : CertTree := (.branch false t203677 [(2,t203678),(5,t203679)])
theorem t191314_ok : checkTreeNode 12 85 14 [1,8,0,6,4,0,7,12,11,2,3] [] [] t191314 = true := by
  dsimp only [t191314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203677_ok,t203678_ok,t203679_ok]
  decide +kernel
def t191313 : CertTree := (.branch false t203674 [(5,t203675),(7,t203676)])
theorem t191313_ok : checkTreeNode 12 85 14 [1,8,12,6,4,0,7,0,11,2,3] [] [] t191313 = true := by
  dsimp only [t191313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203674_ok,t203675_ok,t203676_ok]
  decide +kernel
def t191312 : CertTree := (.conflictDup 4 6 8 11)
theorem t191312_ok : checkTreeNode 12 85 14 [1,8,0,6,4,13,7,11,12,2,3] [] [] t191312 = true := by
  decide +kernel
def t191311 : CertTree := (.conflictDup 0 4 7 11)
theorem t191311_ok : checkTreeNode 12 85 14 [1,8,13,6,4,0,7,11,12,2,3] [] [] t191311 = true := by
  decide +kernel
def t191310 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t191310_ok : checkTreeNode 12 85 14 [1,8,0,6,4,0,7,11,12,2,3] [13] [] t191310 = true := by
  decide +kernel
def t191309 : CertTree := (.conflictDup 6 8 8 11)
theorem t191309_ok : checkTreeNode 12 85 14 [1,8,0,6,4,12,7,11,13,2,3] [] [] t191309 = true := by
  decide +kernel
def t191308 : CertTree := (.conflictDup 2 4 5 7)
theorem t191308_ok : checkTreeNode 12 85 14 [1,8,13,6,4,12,7,11,0,2,3] [] [] t191308 = true := by
  decide +kernel
def t191307 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191307_ok : checkTreeNode 12 85 14 [1,8,0,6,4,12,7,11,0,2,3] [13] [] t191307 = true := by
  decide +kernel
def t191306 : CertTree := (.advance 8 10 t203673)
theorem t191306_ok : checkTreeNode 12 85 14 [1,8,0,6,4,11,7,13,12,2,3] [] [] t191306 = true := by
  dsimp only [t191306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203673_ok]
  decide +kernel
def t191305 : CertTree := (.conflictDup 0 3 4 7)
theorem t191305_ok : checkTreeNode 12 85 14 [1,8,13,6,4,11,7,0,12,2,3] [] [] t191305 = true := by
  decide +kernel
def t191304 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t191304_ok : checkTreeNode 12 85 14 [1,8,0,6,4,11,7,0,12,2,3] [13] [] t191304 = true := by
  decide +kernel
def t191303 : CertTree := (.conflictDup 5 7 8 11)
theorem t191303_ok : checkTreeNode 12 85 14 [1,8,0,6,4,11,7,12,13,2,3] [] [] t191303 = true := by
  decide +kernel
def t191302 : CertTree := (.conflictDup 2 4 6 8)
theorem t191302_ok : checkTreeNode 12 85 14 [1,8,13,6,4,11,7,12,0,2,3] [] [] t191302 = true := by
  decide +kernel
def t191301 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191301_ok : checkTreeNode 12 85 14 [1,8,0,6,4,11,7,12,0,2,3] [13] [] t191301 = true := by
  decide +kernel
def t191300 : CertTree := (.branch false t203670 [(2,t203671),(5,t203672)])
theorem t191300_ok : checkTreeNode 12 85 14 [1,7,0,6,4,0,12,9,11,2,3] [] [] t191300 = true := by
  dsimp only [t191300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203670_ok,t203671_ok,t203672_ok]
  decide +kernel
def t191299 : CertTree := (.conflictDup 4 6 8 11)
theorem t191299_ok : checkTreeNode 12 85 14 [1,7,0,6,4,13,11,9,12,2,3] [] [] t191299 = true := by
  decide +kernel
def t191298 : CertTree := (.conflictDup 1 4 7 11)
theorem t191298_ok : checkTreeNode 12 85 14 [1,7,13,6,4,0,11,9,12,2,3] [] [] t191298 = true := by
  decide +kernel
def t191297 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t191297_ok : checkTreeNode 12 85 14 [1,7,0,6,4,0,11,9,12,2,3] [13] [] t191297 = true := by
  decide +kernel
def t191296 : CertTree := (.conflictDup 4 7 7 11)
theorem t191296_ok : checkTreeNode 12 85 14 [1,7,0,6,4,12,11,9,13,2,3] [] [] t191296 = true := by
  decide +kernel
def t191295 : CertTree := (.conflictDup 1 3 6 8)
theorem t191295_ok : checkTreeNode 12 85 14 [1,7,13,6,4,12,11,9,0,2,3] [] [] t191295 = true := by
  decide +kernel
def t191294 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191294_ok : checkTreeNode 12 85 14 [1,7,0,6,4,12,11,9,0,2,3] [13] [] t191294 = true := by
  decide +kernel
def t191293 : CertTree := (.branch false t203667 [(2,t203668),(5,t203669)])
theorem t191293_ok : checkTreeNode 12 85 14 [1,7,0,6,4,0,9,12,11,2,3] [] [] t191293 = true := by
  dsimp only [t191293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203667_ok,t203668_ok,t203669_ok]
  decide +kernel
def t191292 : CertTree := (.conflictDup 4 6 8 11)
theorem t191292_ok : checkTreeNode 12 85 14 [1,7,0,6,4,13,9,11,12,2,3] [] [] t191292 = true := by
  decide +kernel
def t191291 : CertTree := (.conflictDup 2 5 7 9)
theorem t191291_ok : checkTreeNode 12 85 14 [1,7,13,6,4,0,9,11,12,2,3] [] [] t191291 = true := by
  decide +kernel
def t191290 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t191290_ok : checkTreeNode 12 85 14 [1,7,0,6,4,0,9,11,12,2,3] [13] [] t191290 = true := by
  decide +kernel
def t191289 : CertTree := (.branch false t203665 [(2,t203666)])
theorem t191289_ok : checkTreeNode 12 85 14 [1,7,0,6,4,12,9,11,13,2,3] [] [] t191289 = true := by
  dsimp only [t191289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203665_ok,t203666_ok]
  decide +kernel
def t191288 : CertTree := (.conflictDup 1 3 6 8)
theorem t191288_ok : checkTreeNode 12 85 14 [1,7,13,6,4,12,9,11,0,2,3] [] [] t191288 = true := by
  decide +kernel
def t191287 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191287_ok : checkTreeNode 12 85 14 [1,7,0,6,4,12,9,11,0,2,3] [13] [] t191287 = true := by
  decide +kernel
def t191286 : CertTree := (.conflictDup 3 7 7 11)
theorem t191286_ok : checkTreeNode 12 85 14 [1,7,0,6,4,11,9,13,12,2,3] [] [] t191286 = true := by
  decide +kernel
def t191285 : CertTree := (.conflictDup 1 3 5 7)
theorem t191285_ok : checkTreeNode 12 85 14 [1,7,13,6,4,11,9,0,12,2,3] [] [] t191285 = true := by
  decide +kernel
def t191284 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t191284_ok : checkTreeNode 12 85 14 [1,7,0,6,4,11,9,0,12,2,3] [13] [] t191284 = true := by
  decide +kernel
def t191283 : CertTree := (.branch false t203662 [(2,t203663),(8,t203664)])
theorem t191283_ok : checkTreeNode 12 85 14 [1,7,0,6,4,9,12,11,0,2,3] [] [] t191283 = true := by
  dsimp only [t191283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203662_ok,t203663_ok,t203664_ok]
  decide +kernel
def t191282 : CertTree := (.branch false t203659 [(2,t203660),(8,t203661)])
theorem t191282_ok : checkTreeNode 12 85 14 [1,7,0,6,4,9,11,12,0,2,3] [] [] t191282 = true := by
  dsimp only [t191282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203659_ok,t203660_ok,t203661_ok]
  decide +kernel
def t166694 : CertTree := (.advance 8 10 t191324)
theorem t166694_ok : checkTreeNode 12 85 13 [1,8,0,6,4,0,12,7,11,2,3] [] [] t166694 = true := by
  dsimp only [t166694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191324_ok]
  decide +kernel
def t166693 : CertTree := (.conflictDup 4 6 8 11)
theorem t166693_ok : checkTreeNode 12 85 13 [1,8,0,6,4,12,0,7,11,2,3] [] [] t166693 = true := by
  decide +kernel
def t166692 : CertTree := (.conflictDup 1 3 7 10)
theorem t166692_ok : checkTreeNode 12 85 13 [1,8,12,6,4,0,0,7,11,2,3] [] [] t166692 = true := by
  decide +kernel
def t166691 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t166691_ok : checkTreeNode 12 85 13 [1,8,0,6,4,0,0,7,11,2,3] [12] [] t166691 = true := by
  decide +kernel
def t166690 : CertTree := (.branch false t191321 [(2,t191322),(5,t191323)])
theorem t166690_ok : checkTreeNode 12 85 13 [1,8,0,6,4,0,11,7,12,2,3] [] [] t166690 = true := by
  dsimp only [t166690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191321_ok,t191322_ok,t191323_ok]
  decide +kernel
def t166689 : CertTree := (.branch false t191318 [(2,t191319),(8,t191320)])
theorem t166689_ok : checkTreeNode 12 85 13 [1,8,0,6,4,12,11,7,0,2,3] [] [] t166689 = true := by
  dsimp only [t166689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191318_ok,t191319_ok,t191320_ok]
  decide +kernel
def t166688 : CertTree := (.conflictDup 2 4 6 8)
theorem t166688_ok : checkTreeNode 12 85 13 [1,8,12,6,4,0,11,7,0,2,3] [] [] t166688 = true := by
  decide +kernel
def t166687 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t166687_ok : checkTreeNode 12 85 13 [1,8,0,6,4,0,11,7,0,2,3] [12] [] t166687 = true := by
  decide +kernel
def t166686 : CertTree := (.conflictDup 3 6 7 10)
theorem t166686_ok : checkTreeNode 12 85 13 [1,8,0,6,4,11,0,7,12,2,3] [] [] t166686 = true := by
  decide +kernel
def t166685 : CertTree := (.branch false t191315 [(2,t191316),(8,t191317)])
theorem t166685_ok : checkTreeNode 12 85 13 [1,8,0,6,4,11,12,7,0,2,3] [] [] t166685 = true := by
  dsimp only [t166685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191315_ok,t191316_ok,t191317_ok]
  decide +kernel
def t166684 : CertTree := (.conflictDup 0 3 3 6)
theorem t166684_ok : checkTreeNode 12 85 13 [1,8,12,6,4,11,0,7,0,2,3] [] [] t166684 = true := by
  decide +kernel
def t166683 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t166683_ok : checkTreeNode 12 85 13 [1,8,0,6,4,11,0,7,0,2,3] [12] [] t166683 = true := by
  decide +kernel
def t166682 : CertTree := (.advance 8 10 t191314)
theorem t166682_ok : checkTreeNode 12 85 13 [1,8,0,6,4,0,7,12,11,2,3] [] [] t166682 = true := by
  dsimp only [t166682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191314_ok]
  decide +kernel
def t166681 : CertTree := (.conflictDup 4 6 8 11)
theorem t166681_ok : checkTreeNode 12 85 13 [1,8,0,6,4,12,7,0,11,2,3] [] [] t166681 = true := by
  decide +kernel
def t166680 : CertTree := (.advance 8 10 t191313)
theorem t166680_ok : checkTreeNode 12 85 13 [1,8,12,6,4,0,7,0,11,2,3] [] [] t166680 = true := by
  dsimp only [t166680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191313_ok]
  decide +kernel
def t166679 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t166679_ok : checkTreeNode 12 85 13 [1,8,0,6,4,0,7,0,11,2,3] [12] [] t166679 = true := by
  decide +kernel
def t166678 : CertTree := (.branch false t191310 [(2,t191311),(5,t191312)])
theorem t166678_ok : checkTreeNode 12 85 13 [1,8,0,6,4,0,7,11,12,2,3] [] [] t166678 = true := by
  dsimp only [t166678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191310_ok,t191311_ok,t191312_ok]
  decide +kernel
def t166677 : CertTree := (.branch false t191307 [(2,t191308),(8,t191309)])
theorem t166677_ok : checkTreeNode 12 85 13 [1,8,0,6,4,12,7,11,0,2,3] [] [] t166677 = true := by
  dsimp only [t166677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191307_ok,t191308_ok,t191309_ok]
  decide +kernel
def t166676 : CertTree := (.conflictDup 2 4 6 8)
theorem t166676_ok : checkTreeNode 12 85 13 [1,8,12,6,4,0,7,11,0,2,3] [] [] t166676 = true := by
  decide +kernel
def t166675 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t166675_ok : checkTreeNode 12 85 13 [1,8,0,6,4,0,7,11,0,2,3] [12] [] t166675 = true := by
  decide +kernel
def t166674 : CertTree := (.branch false t191304 [(2,t191305),(7,t191306)])
theorem t166674_ok : checkTreeNode 12 85 13 [1,8,0,6,4,11,7,0,12,2,3] [] [] t166674 = true := by
  dsimp only [t166674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191304_ok,t191305_ok,t191306_ok]
  decide +kernel
def t166673 : CertTree := (.branch false t191301 [(2,t191302),(8,t191303)])
theorem t166673_ok : checkTreeNode 12 85 13 [1,8,0,6,4,11,7,12,0,2,3] [] [] t166673 = true := by
  dsimp only [t166673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191301_ok,t191302_ok,t191303_ok]
  decide +kernel
def t166672 : CertTree := (.conflictDup 2 4 5 7)
theorem t166672_ok : checkTreeNode 12 85 13 [1,8,12,6,4,11,7,0,0,2,3] [] [] t166672 = true := by
  decide +kernel
def t166671 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t166671_ok : checkTreeNode 12 85 13 [1,8,0,6,4,11,7,0,0,2,3] [12] [] t166671 = true := by
  decide +kernel
def t166670 : CertTree := (.conflictDup 2 4 8 11)
theorem t166670_ok : checkTreeNode 12 85 13 [1,8,11,6,4,0,7,0,12,2,3] [] [] t166670 = true := by
  decide +kernel
def t166669 : CertTree := (.conflictDup 1 3 6 8)
theorem t166669_ok : checkTreeNode 12 85 13 [1,8,11,6,4,0,7,12,0,2,3] [] [] t166669 = true := by
  decide +kernel
def t166668 : CertTree := (.conflictDup 1 3 5 7)
theorem t166668_ok : checkTreeNode 12 85 13 [1,8,11,6,4,12,7,0,0,2,3] [] [] t166668 = true := by
  decide +kernel
def t166667 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t166667_ok : checkTreeNode 12 85 13 [1,8,11,6,4,0,7,0,0,2,3] [12] [] t166667 = true := by
  decide +kernel
def t166666 : CertTree := (.advance 8 10 t191300)
theorem t166666_ok : checkTreeNode 12 85 13 [1,7,0,6,4,0,12,9,11,2,3] [] [] t166666 = true := by
  dsimp only [t166666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191300_ok]
  decide +kernel
def t166665 : CertTree := (.conflictDup 4 6 8 11)
theorem t166665_ok : checkTreeNode 12 85 13 [1,7,0,6,4,12,0,9,11,2,3] [] [] t166665 = true := by
  decide +kernel
def t166664 : CertTree := (.conflictDup 1 4 7 11)
theorem t166664_ok : checkTreeNode 12 85 13 [1,7,12,6,4,0,0,9,11,2,3] [] [] t166664 = true := by
  decide +kernel
def t166663 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t166663_ok : checkTreeNode 12 85 13 [1,7,0,6,4,0,0,9,11,2,3] [12] [] t166663 = true := by
  decide +kernel
def t166662 : CertTree := (.branch false t191297 [(2,t191298),(5,t191299)])
theorem t166662_ok : checkTreeNode 12 85 13 [1,7,0,6,4,0,11,9,12,2,3] [] [] t166662 = true := by
  dsimp only [t166662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191297_ok,t191298_ok,t191299_ok]
  decide +kernel
def t166661 : CertTree := (.branch false t191294 [(2,t191295),(8,t191296)])
theorem t166661_ok : checkTreeNode 12 85 13 [1,7,0,6,4,12,11,9,0,2,3] [] [] t166661 = true := by
  dsimp only [t166661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191294_ok,t191295_ok,t191296_ok]
  decide +kernel
def t166660 : CertTree := (.conflictDup 0 3 6 8)
theorem t166660_ok : checkTreeNode 12 85 13 [1,7,12,6,4,0,11,9,0,2,3] [] [] t166660 = true := by
  decide +kernel
def t166659 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t166659_ok : checkTreeNode 12 85 13 [1,7,0,6,4,0,11,9,0,2,3] [12] [] t166659 = true := by
  decide +kernel
def t166658 : CertTree := (.conflictDup 3 6 7 9)
theorem t166658_ok : checkTreeNode 12 85 13 [1,7,0,6,4,11,0,9,12,2,3] [] [] t166658 = true := by
  decide +kernel
def t166657 : CertTree := (.conflictDup 3 6 6 8)
theorem t166657_ok : checkTreeNode 12 85 13 [1,7,0,6,4,11,12,9,0,2,3] [] [] t166657 = true := by
  decide +kernel
def t166656 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca),(1666,p 0x39ce)] [])
theorem t166656_ok : checkTreeNode 12 85 13 [1,7,12,6,4,11,0,9,0,2,3] [] [] t166656 = true := by
  decide +kernel
def t166655 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t166655_ok : checkTreeNode 12 85 13 [1,7,0,6,4,11,0,9,0,2,3] [12] [] t166655 = true := by
  decide +kernel
def t166654 : CertTree := (.advance 8 10 t191293)
theorem t166654_ok : checkTreeNode 12 85 13 [1,7,0,6,4,0,9,12,11,2,3] [] [] t166654 = true := by
  dsimp only [t166654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191293_ok]
  decide +kernel
def t166653 : CertTree := (.conflictDup 4 6 8 11)
theorem t166653_ok : checkTreeNode 12 85 13 [1,7,0,6,4,12,9,0,11,2,3] [] [] t166653 = true := by
  decide +kernel
def t166652 : CertTree := (.dual 5 [(1,p 0x2e420e3c73143188)] [])
theorem t166652_ok : checkTreeNode 12 85 13 [1,7,12,6,4,0,9,0,11,2,3] [] [] t166652 = true := by
  decide +kernel
def t166651 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t166651_ok : checkTreeNode 12 85 13 [1,7,0,6,4,0,9,0,11,2,3] [12] [] t166651 = true := by
  decide +kernel
def t166650 : CertTree := (.branch false t191290 [(2,t191291),(5,t191292)])
theorem t166650_ok : checkTreeNode 12 85 13 [1,7,0,6,4,0,9,11,12,2,3] [] [] t166650 = true := by
  dsimp only [t166650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191290_ok,t191291_ok,t191292_ok]
  decide +kernel
def t166649 : CertTree := (.branch false t191287 [(2,t191288),(8,t191289)])
theorem t166649_ok : checkTreeNode 12 85 13 [1,7,0,6,4,12,9,11,0,2,3] [] [] t166649 = true := by
  dsimp only [t166649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191287_ok,t191288_ok,t191289_ok]
  decide +kernel
def t166648 : CertTree := (.conflictDup 0 3 6 8)
theorem t166648_ok : checkTreeNode 12 85 13 [1,7,12,6,4,0,9,11,0,2,3] [] [] t166648 = true := by
  decide +kernel
def t166647 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t166647_ok : checkTreeNode 12 85 13 [1,7,0,6,4,0,9,11,0,2,3] [12] [] t166647 = true := by
  decide +kernel
def t166646 : CertTree := (.branch false t191284 [(2,t191285),(7,t191286)])
theorem t166646_ok : checkTreeNode 12 85 13 [1,7,0,6,4,11,9,0,12,2,3] [] [] t166646 = true := by
  dsimp only [t166646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191284_ok,t191285_ok,t191286_ok]
  decide +kernel
def t166645 : CertTree := (.conflictDup 3 6 6 8)
theorem t166645_ok : checkTreeNode 12 85 13 [1,7,0,6,4,11,9,12,0,2,3] [] [] t166645 = true := by
  decide +kernel
def t166644 : CertTree := (.conflictDup 0 3 5 7)
theorem t166644_ok : checkTreeNode 12 85 13 [1,7,12,6,4,11,9,0,0,2,3] [] [] t166644 = true := by
  decide +kernel
def t166643 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t166643_ok : checkTreeNode 12 85 13 [1,7,0,6,4,11,9,0,0,2,3] [12] [] t166643 = true := by
  decide +kernel
def t166642 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t166642_ok : checkTreeNode 12 85 13 [1,7,0,6,4,9,0,11,12,2,3] [] [] t166642 = true := by
  decide +kernel
def t166641 : CertTree := (.advance 4 6 t191283)
theorem t166641_ok : checkTreeNode 12 85 13 [1,7,0,6,4,9,12,11,0,2,3] [] [] t166641 = true := by
  dsimp only [t166641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191283_ok]
  decide +kernel
def t166640 : CertTree := (.conflictDup 1 3 3 6)
theorem t166640_ok : checkTreeNode 12 85 13 [1,7,12,6,4,9,0,11,0,2,3] [] [] t166640 = true := by
  decide +kernel
def t166639 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t166639_ok : checkTreeNode 12 85 13 [1,7,0,6,4,9,0,11,0,2,3] [12] [] t166639 = true := by
  decide +kernel
def t166638 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t166638_ok : checkTreeNode 12 85 13 [1,7,0,6,4,9,11,0,12,2,3] [] [] t166638 = true := by
  decide +kernel
def t166637 : CertTree := (.advance 4 6 t191282)
theorem t166637_ok : checkTreeNode 12 85 13 [1,7,0,6,4,9,11,12,0,2,3] [] [] t166637 = true := by
  dsimp only [t166637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191282_ok]
  decide +kernel
def t166636 : CertTree := (.conflictDup 0 3 5 7)
theorem t166636_ok : checkTreeNode 12 85 13 [1,7,12,6,4,9,11,0,0,2,3] [] [] t166636 = true := by
  decide +kernel
def t166635 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t166635_ok : checkTreeNode 12 85 13 [1,7,0,6,4,9,11,0,0,2,3] [12] [] t166635 = true := by
  decide +kernel
def t130806 : CertTree := (.branch false t166691 [(2,t166692),(5,t166693),(6,t166694)])
theorem t130806_ok : checkTreeNode 12 85 12 [1,8,0,6,4,0,0,7,11,2,3] [] [] t130806 = true := by
  dsimp only [t130806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166691_ok,t166692_ok,t166693_ok,t166694_ok]
  decide +kernel
def t130805 : CertTree := (.branch false t166687 [(2,t166688),(5,t166689),(8,t166690)])
theorem t130805_ok : checkTreeNode 12 85 12 [1,8,0,6,4,0,11,7,0,2,3] [] [] t130805 = true := by
  dsimp only [t130805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166687_ok,t166688_ok,t166689_ok,t166690_ok]
  decide +kernel
def t130804 : CertTree := (.branch false t166683 [(2,t166684),(6,t166685),(8,t166686)])
theorem t130804_ok : checkTreeNode 12 85 12 [1,8,0,6,4,11,0,7,0,2,3] [] [] t130804 = true := by
  dsimp only [t130804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166683_ok,t166684_ok,t166685_ok,t166686_ok]
  decide +kernel
def t130803 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t130803_ok : checkTreeNode 12 85 12 [1,8,11,6,4,0,0,7,0,2,3] [] [] t130803 = true := by
  decide +kernel
def t130802 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t130802_ok : checkTreeNode 12 85 12 [1,8,0,6,4,0,0,7,0,2,3] [11] [] t130802 = true := by
  decide +kernel
def t130801 : CertTree := (.branch false t166679 [(2,t166680),(5,t166681),(7,t166682)])
theorem t130801_ok : checkTreeNode 12 85 12 [1,8,0,6,4,0,7,0,11,2,3] [] [] t130801 = true := by
  dsimp only [t130801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166679_ok,t166680_ok,t166681_ok,t166682_ok]
  decide +kernel
def t130800 : CertTree := (.branch false t166675 [(2,t166676),(5,t166677),(8,t166678)])
theorem t130800_ok : checkTreeNode 12 85 12 [1,8,0,6,4,0,7,11,0,2,3] [] [] t130800 = true := by
  dsimp only [t130800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166675_ok,t166676_ok,t166677_ok,t166678_ok]
  decide +kernel
def t130799 : CertTree := (.branch false t166671 [(2,t166672),(7,t166673),(8,t166674)])
theorem t130799_ok : checkTreeNode 12 85 12 [1,8,0,6,4,11,7,0,0,2,3] [] [] t130799 = true := by
  dsimp only [t130799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166671_ok,t166672_ok,t166673_ok,t166674_ok]
  decide +kernel
def t130798 : CertTree := (.branch false t166667 [(5,t166668),(7,t166669),(8,t166670)])
theorem t130798_ok : checkTreeNode 12 85 12 [1,8,11,6,4,0,7,0,0,2,3] [] [] t130798 = true := by
  dsimp only [t130798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166667_ok,t166668_ok,t166669_ok,t166670_ok]
  decide +kernel
def t130797 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t130797_ok : checkTreeNode 12 85 12 [1,8,0,6,4,0,7,0,0,2,3] [11] [] t130797 = true := by
  decide +kernel
def t130796 : CertTree := (.branch false t166663 [(2,t166664),(5,t166665),(6,t166666)])
theorem t130796_ok : checkTreeNode 12 85 12 [1,7,0,6,4,0,0,9,11,2,3] [] [] t130796 = true := by
  dsimp only [t130796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166663_ok,t166664_ok,t166665_ok,t166666_ok]
  decide +kernel
def t130795 : CertTree := (.branch false t166659 [(2,t166660),(5,t166661),(8,t166662)])
theorem t130795_ok : checkTreeNode 12 85 12 [1,7,0,6,4,0,11,9,0,2,3] [] [] t130795 = true := by
  dsimp only [t130795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166659_ok,t166660_ok,t166661_ok,t166662_ok]
  decide +kernel
def t130794 : CertTree := (.branch false t166655 [(2,t166656),(6,t166657),(8,t166658)])
theorem t130794_ok : checkTreeNode 12 85 12 [1,7,0,6,4,11,0,9,0,2,3] [] [] t130794 = true := by
  dsimp only [t130794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166655_ok,t166656_ok,t166657_ok,t166658_ok]
  decide +kernel
def t130793 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t130793_ok : checkTreeNode 12 85 12 [1,7,11,6,4,0,0,9,0,2,3] [] [] t130793 = true := by
  decide +kernel
def t130792 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t130792_ok : checkTreeNode 12 85 12 [1,7,0,6,4,0,0,9,0,2,3] [11] [] t130792 = true := by
  decide +kernel
def t130791 : CertTree := (.branch false t166651 [(2,t166652),(5,t166653),(7,t166654)])
theorem t130791_ok : checkTreeNode 12 85 12 [1,7,0,6,4,0,9,0,11,2,3] [] [] t130791 = true := by
  dsimp only [t130791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166651_ok,t166652_ok,t166653_ok,t166654_ok]
  decide +kernel
def t130790 : CertTree := (.branch false t166647 [(2,t166648),(5,t166649),(8,t166650)])
theorem t130790_ok : checkTreeNode 12 85 12 [1,7,0,6,4,0,9,11,0,2,3] [] [] t130790 = true := by
  dsimp only [t130790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166647_ok,t166648_ok,t166649_ok,t166650_ok]
  decide +kernel
def t130789 : CertTree := (.branch false t166643 [(2,t166644),(7,t166645),(8,t166646)])
theorem t130789_ok : checkTreeNode 12 85 12 [1,7,0,6,4,11,9,0,0,2,3] [] [] t130789 = true := by
  dsimp only [t130789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166643_ok,t166644_ok,t166645_ok,t166646_ok]
  decide +kernel
def t130788 : CertTree := (.dual 11 [(1,p 0xbae420e3c73143988),(1,p 0xbaa420e3c73143188)] [])
theorem t130788_ok : checkTreeNode 12 85 12 [1,7,11,6,4,0,9,0,0,2,3] [] [] t130788 = true := by
  decide +kernel
def t130787 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t130787_ok : checkTreeNode 12 85 12 [1,7,0,6,4,0,9,0,0,2,3] [11] [] t130787 = true := by
  decide +kernel
def t130786 : CertTree := (.conflictDup 4 6 8 10)
theorem t130786_ok : checkTreeNode 12 85 12 [1,7,0,6,4,9,0,0,11,2,3] [] [] t130786 = true := by
  decide +kernel
def t130785 : CertTree := (.branch false t166639 [(2,t166640),(6,t166641),(8,t166642)])
theorem t130785_ok : checkTreeNode 12 85 12 [1,7,0,6,4,9,0,11,0,2,3] [] [] t130785 = true := by
  dsimp only [t130785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166639_ok,t166640_ok,t166641_ok,t166642_ok]
  decide +kernel
def t130784 : CertTree := (.branch false t166635 [(2,t166636),(7,t166637),(8,t166638)])
theorem t130784_ok : checkTreeNode 12 85 12 [1,7,0,6,4,9,11,0,0,2,3] [] [] t130784 = true := by
  dsimp only [t130784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166635_ok,t166636_ok,t166637_ok,t166638_ok]
  decide +kernel
def t130783 : CertTree := (.conflictDup 0 3 3 6)
theorem t130783_ok : checkTreeNode 12 85 12 [1,7,11,6,4,9,0,0,0,2,3] [] [] t130783 = true := by
  decide +kernel
def t130782 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t130782_ok : checkTreeNode 12 85 12 [1,7,0,6,4,9,0,0,0,2,3] [11] [] t130782 = true := by
  decide +kernel
def t92945 : CertTree := (.branch false t130802 [(2,t130803),(5,t130804),(6,t130805),(8,t130806)])
theorem t92945_ok : checkTreeNode 12 85 11 [1,8,0,6,4,0,0,7,0,2,3] [] [] t92945 = true := by
  dsimp only [t92945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130802_ok,t130803_ok,t130804_ok,t130805_ok,t130806_ok]
  decide +kernel
def t92944 : CertTree := (.branch false t130797 [(2,t130798),(5,t130799),(7,t130800),(8,t130801)])
theorem t92944_ok : checkTreeNode 12 85 11 [1,8,0,6,4,0,7,0,0,2,3] [] [] t92944 = true := by
  dsimp only [t92944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130797_ok,t130798_ok,t130799_ok,t130800_ok,t130801_ok]
  decide +kernel
def t92943 : CertTree := (.branch false t130792 [(2,t130793),(5,t130794),(6,t130795),(8,t130796)])
theorem t92943_ok : checkTreeNode 12 85 11 [1,7,0,6,4,0,0,9,0,2,3] [] [] t92943 = true := by
  dsimp only [t92943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130792_ok,t130793_ok,t130794_ok,t130795_ok,t130796_ok]
  decide +kernel
def t92942 : CertTree := (.branch false t130787 [(2,t130788),(5,t130789),(7,t130790),(8,t130791)])
theorem t92942_ok : checkTreeNode 12 85 11 [1,7,0,6,4,0,9,0,0,2,3] [] [] t92942 = true := by
  dsimp only [t92942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130787_ok,t130788_ok,t130789_ok,t130790_ok,t130791_ok]
  decide +kernel
def t92941 : CertTree := (.branch false t130782 [(2,t130783),(6,t130784),(7,t130785),(8,t130786)])
theorem t92941_ok : checkTreeNode 12 85 11 [1,7,0,6,4,9,0,0,0,2,3] [] [] t92941 = true := by
  dsimp only [t92941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130782_ok,t130783_ok,t130784_ok,t130785_ok,t130786_ok]
  decide +kernel
def t56343 : CertTree := (.conflictDup 3 6 7 10)
theorem t56343_ok : checkTreeNode 12 85 10 [1,0,0,6,4,8,0,7,9,2,3] [] [] t56343 = true := by
  decide +kernel
def t56342 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882)] [])
theorem t56342_ok : checkTreeNode 12 85 10 [1,0,0,6,4,8,9,7,0,2,3] [] [] t56342 = true := by
  decide +kernel
def t56341 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56341_ok : checkTreeNode 12 85 10 [1,0,9,6,4,8,0,7,0,2,3] [] [] t56341 = true := by
  decide +kernel
def t56340 : CertTree := (.conflictDup 0 2 3 5)
theorem t56340_ok : checkTreeNode 12 85 10 [1,9,0,6,4,8,0,7,0,2,3] [] [] t56340 = true := by
  decide +kernel
def t56339 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t56339_ok : checkTreeNode 12 85 10 [1,0,0,6,4,8,0,7,0,2,3] [9] [] t56339 = true := by
  decide +kernel
def t56338 : CertTree := (.advance 3 5 t92945)
theorem t56338_ok : checkTreeNode 12 85 10 [1,8,0,6,4,0,0,7,0,2,3] [] [] t56338 = true := by
  dsimp only [t56338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92945_ok]
  decide +kernel
def t56337 : CertTree := (.advance 3 5 t92944)
theorem t56337_ok : checkTreeNode 12 85 10 [1,8,0,6,4,0,7,0,0,2,3] [] [] t56337 = true := by
  dsimp only [t56337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92944_ok]
  decide +kernel
def t56336 : CertTree := (.conflictDup 4 6 8 10)
theorem t56336_ok : checkTreeNode 12 85 10 [1,0,0,6,4,7,0,8,9,2,3] [] [] t56336 = true := by
  decide +kernel
def t56335 : CertTree := (.conflictDup 3 6 6 8)
theorem t56335_ok : checkTreeNode 12 85 10 [1,0,0,6,4,7,9,8,0,2,3] [] [] t56335 = true := by
  decide +kernel
def t56334 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56334_ok : checkTreeNode 12 85 10 [1,0,9,6,4,7,0,8,0,2,3] [] [] t56334 = true := by
  decide +kernel
def t56333 : CertTree := (.conflictDup 0 2 3 5)
theorem t56333_ok : checkTreeNode 12 85 10 [1,9,0,6,4,7,0,8,0,2,3] [] [] t56333 = true := by
  decide +kernel
def t56332 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t56332_ok : checkTreeNode 12 85 10 [1,0,0,6,4,7,0,8,0,2,3] [9] [] t56332 = true := by
  decide +kernel
def t56331 : CertTree := (.dual 9999 [(714,p 0x5d13c7314398834518828c2),(1429,p 0x113c631820c6),(3571,p 0x89e318c),(1429,p 0x2239ce)] [])
theorem t56331_ok : checkTreeNode 12 85 10 [1,7,0,6,4,0,0,0,9,2,3] [] [] t56331 = true := by
  decide +kernel
def t56330 : CertTree := (.advance 3 5 t92943)
theorem t56330_ok : checkTreeNode 12 85 10 [1,7,0,6,4,0,0,9,0,2,3] [] [] t56330 = true := by
  dsimp only [t56330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92943_ok]
  decide +kernel
def t56329 : CertTree := (.advance 3 5 t92942)
theorem t56329_ok : checkTreeNode 12 85 10 [1,7,0,6,4,0,9,0,0,2,3] [] [] t56329 = true := by
  dsimp only [t56329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92942_ok]
  decide +kernel
def t56328 : CertTree := (.advance 3 5 t92941)
theorem t56328_ok : checkTreeNode 12 85 10 [1,7,0,6,4,9,0,0,0,2,3] [] [] t56328 = true := by
  dsimp only [t56328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92941_ok]
  decide +kernel
def t56327 : CertTree := (.dual 6 [(1,p 0x175d14473143188)] [])
theorem t56327_ok : checkTreeNode 12 85 10 [1,7,9,6,4,0,0,0,0,2,3] [] [] t56327 = true := by
  decide +kernel
def t56326 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t56326_ok : checkTreeNode 12 85 10 [1,7,0,6,4,0,0,0,0,2,3] [9] [] t56326 = true := by
  decide +kernel
def t30142 : CertTree := (.conflictDup 3 5 8 10)
theorem t30142_ok : checkTreeNode 12 85 9 [1,0,0,6,4,0,0,7,8,2,3] [] [] t30142 = true := by
  decide +kernel
def t30141 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t30141_ok : checkTreeNode 12 85 9 [1,0,0,6,4,0,8,7,0,2,3] [] [] t30141 = true := by
  decide +kernel
def t30140 : CertTree := (.branch false t56339 [(1,t56340),(2,t56341),(6,t56342),(8,t56343)])
theorem t30140_ok : checkTreeNode 12 85 9 [1,0,0,6,4,8,0,7,0,2,3] [] [] t30140 = true := by
  dsimp only [t30140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56339_ok,t56340_ok,t56341_ok,t56342_ok,t56343_ok]
  decide +kernel
def t30139 : CertTree := (.dual 10000 [(114,p 0xb9694174c8314398818c3162882),(454,p 0xb969417448314398818c3162882),(227,p 0xb969417447314318818c3162882),(455,p 0xb969411447314318818c3162882)] [])
theorem t30139_ok : checkTreeNode 12 85 9 [1,0,8,6,4,0,0,7,0,2,3] [] [] t30139 = true := by
  decide +kernel
def t30138 : CertTree := (.advance 0 2 t56338)
theorem t30138_ok : checkTreeNode 12 85 9 [1,8,0,6,4,0,0,7,0,2,3] [] [] t30138 = true := by
  dsimp only [t30138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56338_ok]
  decide +kernel
def t30137 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t30137_ok : checkTreeNode 12 85 9 [1,0,0,6,4,0,0,7,0,2,3] [8] [] t30137 = true := by
  decide +kernel
def t30136 : CertTree := (.conflictDup 3 5 8 10)
theorem t30136_ok : checkTreeNode 12 85 9 [1,0,0,6,4,0,7,0,8,2,3] [] [] t30136 = true := by
  decide +kernel
def t30135 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t30135_ok : checkTreeNode 12 85 9 [1,0,0,6,4,0,7,8,0,2,3] [] [] t30135 = true := by
  decide +kernel
def t30134 : CertTree := (.dual 10003 [(385,p 0xbae5a0e210610828841079a3082),(128,p 0xbae5a0e21061082884107962882),(1795,p 0x1744841c48a1082),(769,p 0x21080a1082)] [])
theorem t30134_ok : checkTreeNode 12 85 9 [1,0,0,6,4,8,7,0,0,2,3] [] [] t30134 = true := by
  decide +kernel
def t30133 : CertTree := (.dual 9999 [(1000,p 0xbae5a0e44731439881cc3162882),(333,p 0x2e890838f18c5122082)] [])
theorem t30133_ok : checkTreeNode 12 85 9 [1,0,8,6,4,0,7,0,0,2,3] [] [] t30133 = true := by
  decide +kernel
def t30132 : CertTree := (.advance 0 2 t56337)
theorem t30132_ok : checkTreeNode 12 85 9 [1,8,0,6,4,0,7,0,0,2,3] [] [] t30132 = true := by
  dsimp only [t30132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56337_ok]
  decide +kernel
def t30131 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t30131_ok : checkTreeNode 12 85 9 [1,0,0,6,4,0,7,0,0,2,3] [8] [] t30131 = true := by
  decide +kernel
def t30130 : CertTree := (.conflictDup 3 5 8 10)
theorem t30130_ok : checkTreeNode 12 85 9 [1,0,0,6,4,7,0,0,8,2,3] [] [] t30130 = true := by
  decide +kernel
def t30129 : CertTree := (.branch false t56332 [(1,t56333),(2,t56334),(6,t56335),(8,t56336)])
theorem t30129_ok : checkTreeNode 12 85 9 [1,0,0,6,4,7,0,8,0,2,3] [] [] t30129 = true := by
  dsimp only [t30129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56332_ok,t56333_ok,t56334_ok,t56335_ok,t56336_ok]
  decide +kernel
def t30128 : CertTree := (.dual 80 [(1,p 0xbae5a0e2d0614828841079a3082),(3,p 0xbae520e210610828841079a3082),(14,p 0x1744841c48a1082),(6,p 0x21080a1082)] [])
theorem t30128_ok : checkTreeNode 12 85 9 [1,0,0,6,4,7,8,0,0,2,3] [] [] t30128 = true := by
  decide +kernel
def t30127 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t30127_ok : checkTreeNode 12 85 9 [1,0,8,6,4,7,0,0,0,2,3] [] [] t30127 = true := by
  decide +kernel
def t30126 : CertTree := (.dual 9999 [(833,p 0xbae890730739439c834518828c2),(1667,p 0x1744739c18c6),(3333,p 0x2239ce)] [])
theorem t30126_ok : checkTreeNode 12 85 9 [1,8,0,6,4,7,0,0,0,2,3] [] [] t30126 = true := by
  decide +kernel
def t30125 : CertTree := (.dual 48 [(2,p 0x175d724e61072873906962882),(1,p 0xbae99073073945922082),(2,p 0xbae89073073944922082),(3,p 0x5d144739838e1882),(1,p 0x111ce70a1082)] [])
theorem t30125_ok : checkTreeNode 12 85 9 [1,0,0,6,4,7,0,0,0,2,3] [8] [] t30125 = true := by
  decide +kernel
def t30124 : CertTree := (.branch false t56326 [(2,t56327),(5,t56328),(6,t56329),(7,t56330),(8,t56331)])
theorem t30124_ok : checkTreeNode 12 85 9 [1,7,0,6,4,0,0,0,0,2,3] [] [] t30124 = true := by
  dsimp only [t30124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56326_ok,t56327_ok,t56328_ok,t56329_ok,t56330_ok,t56331_ok]
  decide +kernel
def t15263 : CertTree := (.dual 9998 [(714,p 0xbae99062873106962882),(715,p 0x44f34631448a1082),(1428,p 0x113c631838a1082)] [])
theorem t15263_ok : checkTreeNode 12 85 8 [1,0,0,6,4,0,0,0,7,2,3] [] [] t15263 = true := by
  decide +kernel
def t15262 : CertTree := (.branch false t30137 [(1,t30138),(2,t30139),(5,t30140),(6,t30141),(8,t30142)])
theorem t15262_ok : checkTreeNode 12 85 8 [1,0,0,6,4,0,0,7,0,2,3] [] [] t15262 = true := by
  dsimp only [t15262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30137_ok,t30138_ok,t30139_ok,t30140_ok,t30141_ok,t30142_ok]
  decide +kernel
def t15261 : CertTree := (.branch false t30131 [(1,t30132),(2,t30133),(5,t30134),(7,t30135),(8,t30136)])
theorem t15261_ok : checkTreeNode 12 85 8 [1,0,0,6,4,0,7,0,0,2,3] [] [] t15261 = true := by
  dsimp only [t15261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30131_ok,t30132_ok,t30133_ok,t30134_ok,t30135_ok,t30136_ok]
  decide +kernel
def t15260 : CertTree := (.branch false t30125 [(1,t30126),(2,t30127),(6,t30128),(7,t30129),(8,t30130)])
theorem t15260_ok : checkTreeNode 12 85 8 [1,0,0,6,4,7,0,0,0,2,3] [] [] t15260 = true := by
  dsimp only [t15260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30125_ok,t30126_ok,t30127_ok,t30128_ok,t30129_ok,t30130_ok]
  decide +kernel
def t15259 : CertTree := (.dual 10001 [(156,p 0x175d744831439881cc3162882),(313,p 0x175d744731439881cc3162882),(312,p 0x175d5447314398818c3162882),(157,p 0x175d5447314318818c3162882),(156,p 0x175d3447314318818c3162882),(156,p 0x175d13c7314318818c3162882)] [])
theorem t15259_ok : checkTreeNode 12 85 8 [1,0,7,6,4,0,0,0,0,2,3] [] [] t15259 = true := by
  decide +kernel
def t15258 : CertTree := (.advance 0 2 t30124)
theorem t15258_ok : checkTreeNode 12 85 8 [1,7,0,6,4,0,0,0,0,2,3] [] [] t15258 = true := by
  dsimp only [t15258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30124_ok]
  decide +kernel
def t15257 : CertTree := (.dual 48 [(2,p 0x2ebae99062873106962882),(1,p 0x2eba688e62863105922082),(2,p 0x2eba288e62863104922082),(3,p 0x174513c631438e1882),(1,p 0x44f18c60a1082)] [])
theorem t15257_ok : checkTreeNode 12 85 8 [1,0,0,6,4,0,0,0,0,2,3] [7] [] t15257 = true := by
  decide +kernel
def t7164 : CertTree := (.branch false t15257 [(1,t15258),(2,t15259),(5,t15260),(6,t15261),(7,t15262),(8,t15263)])
theorem t7164_ok : checkTreeNode 12 85 7 [1,0,0,6,4,0,0,0,0,2,3] [] [] t7164 = true := by
  dsimp only [t7164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15257_ok,t15258_ok,t15259_ok,t15260_ok,t15261_ok,t15262_ok,t15263_ok]
  decide +kernel
end Pure12L85
