import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207287 : CertTree := (.conflictDup 5 7 8 11)
theorem t207287_ok : checkTreeNode 12 85 15 [3,1,0,6,7,5,14,11,9,8,2] [] [] t207287 = true := by
  decide +kernel
def t207286 : CertTree := (.conflictDup 1 5 7 10)
theorem t207286_ok : checkTreeNode 12 85 15 [3,1,14,6,7,5,0,11,9,8,2] [] [] t207286 = true := by
  decide +kernel
def t207285 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t207285_ok : checkTreeNode 12 85 15 [3,1,0,6,7,5,0,11,9,8,2] [14] [] t207285 = true := by
  decide +kernel
def t207284 : CertTree := (.conflictDup 4 7 7 9)
theorem t207284_ok : checkTreeNode 12 85 15 [3,1,0,6,7,5,11,14,9,8,2] [] [] t207284 = true := by
  decide +kernel
def t207283 : CertTree := (.conflictDup 0 3 3 6)
theorem t207283_ok : checkTreeNode 12 85 15 [3,1,14,6,7,5,11,0,9,8,2] [] [] t207283 = true := by
  decide +kernel
def t207282 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207282_ok : checkTreeNode 12 85 15 [3,1,0,6,7,5,11,0,9,8,2] [14] [] t207282 = true := by
  decide +kernel
def t207281 : CertTree := (.conflictDup 5 7 8 10)
theorem t207281_ok : checkTreeNode 12 85 15 [3,1,0,6,7,5,14,9,11,8,2] [] [] t207281 = true := by
  decide +kernel
def t207280 : CertTree := (.conflictDup 1 4 8 11)
theorem t207280_ok : checkTreeNode 12 85 15 [3,1,14,6,7,5,0,9,11,8,2] [] [] t207280 = true := by
  decide +kernel
def t207279 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t207279_ok : checkTreeNode 12 85 15 [3,1,0,6,7,5,0,9,11,8,2] [14] [] t207279 = true := by
  decide +kernel
def t207278 : CertTree := (.conflictDup 4 7 7 9)
theorem t207278_ok : checkTreeNode 12 85 15 [3,1,0,6,7,5,10,14,8,9,2] [] [] t207278 = true := by
  decide +kernel
def t207277 : CertTree := (.conflictDup 1 3 5 7)
theorem t207277_ok : checkTreeNode 12 85 15 [3,1,14,6,7,5,10,0,8,9,2] [] [] t207277 = true := by
  decide +kernel
def t207276 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207276_ok : checkTreeNode 12 85 15 [3,1,0,6,7,5,10,0,8,9,2] [14] [] t207276 = true := by
  decide +kernel
def t199773 : CertTree := (.conflictDup 3 5 8 11)
theorem t199773_ok : checkTreeNode 12 85 14 [3,1,0,6,13,5,7,11,9,8,2] [] [] t199773 = true := by
  decide +kernel
def t199772 : CertTree := (.conflictDup 2 4 8 11)
theorem t199772_ok : checkTreeNode 12 85 14 [3,1,13,6,0,5,7,11,9,8,2] [] [] t199772 = true := by
  decide +kernel
def t199771 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199771_ok : checkTreeNode 12 85 14 [3,1,0,6,0,5,7,11,9,8,2] [13] [] t199771 = true := by
  decide +kernel
def t199770 : CertTree := (.conflictDup 5 8 8 11)
theorem t199770_ok : checkTreeNode 12 85 14 [3,1,0,6,9,5,7,11,13,8,2] [] [] t199770 = true := by
  decide +kernel
def t199769 : CertTree := (.conflictDup 0 4 5 8)
theorem t199769_ok : checkTreeNode 12 85 14 [3,1,13,6,9,5,7,11,0,8,2] [] [] t199769 = true := by
  decide +kernel
def t199768 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199768_ok : checkTreeNode 12 85 14 [3,1,0,6,9,5,7,11,0,8,2] [13] [] t199768 = true := by
  decide +kernel
def t199767 : CertTree := (.conflictDup 3 6 7 9)
theorem t199767_ok : checkTreeNode 12 85 14 [3,1,0,6,10,5,7,13,8,9,2] [] [] t199767 = true := by
  decide +kernel
def t199766 : CertTree := (.conflictDup 2 4 8 11)
theorem t199766_ok : checkTreeNode 12 85 14 [3,1,13,6,10,5,7,0,8,9,2] [] [] t199766 = true := by
  decide +kernel
def t199765 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199765_ok : checkTreeNode 12 85 14 [3,1,0,6,10,5,7,0,8,9,2] [13] [] t199765 = true := by
  decide +kernel
def t199764 : CertTree := (.branch false t207285 [(2,t207286),(6,t207287)])
theorem t199764_ok : checkTreeNode 12 85 14 [3,1,0,6,7,5,0,11,9,8,2] [] [] t199764 = true := by
  dsimp only [t199764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207285_ok,t207286_ok,t207287_ok]
  decide +kernel
def t199763 : CertTree := (.branch false t207282 [(2,t207283),(7,t207284)])
theorem t199763_ok : checkTreeNode 12 85 14 [3,1,0,6,7,5,11,0,9,8,2] [] [] t199763 = true := by
  dsimp only [t199763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207282_ok,t207283_ok,t207284_ok]
  decide +kernel
def t199762 : CertTree := (.branch false t207279 [(2,t207280),(6,t207281)])
theorem t199762_ok : checkTreeNode 12 85 14 [3,1,0,6,7,5,0,9,11,8,2] [] [] t199762 = true := by
  dsimp only [t199762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207279_ok,t207280_ok,t207281_ok]
  decide +kernel
def t199761 : CertTree := (.branch false t207276 [(2,t207277),(7,t207278)])
theorem t199761_ok : checkTreeNode 12 85 14 [3,1,0,6,7,5,10,0,8,9,2] [] [] t199761 = true := by
  dsimp only [t199761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207276_ok,t207277_ok,t207278_ok]
  decide +kernel
def t199760 : CertTree := (.conflictDup 4 6 8 10)
theorem t199760_ok : checkTreeNode 12 85 14 [3,1,10,0,5,13,9,7,12,6,2] [] [] t199760 = true := by
  decide +kernel
def t199759 : CertTree := (.conflictDup 3 5 8 10)
theorem t199759_ok : checkTreeNode 12 85 14 [3,1,10,13,5,0,9,7,12,6,2] [] [] t199759 = true := by
  decide +kernel
def t199758 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199758_ok : checkTreeNode 12 85 14 [3,1,10,0,5,0,9,7,12,6,2] [13] [] t199758 = true := by
  decide +kernel
def t199757 : CertTree := (.conflictDup 5 7 8 11)
theorem t199757_ok : checkTreeNode 12 85 14 [3,1,10,0,5,12,9,7,13,6,2] [] [] t199757 = true := by
  decide +kernel
def t199756 : CertTree := (.conflictDup 2 5 5 8)
theorem t199756_ok : checkTreeNode 12 85 14 [3,1,10,13,5,12,9,7,0,6,2] [] [] t199756 = true := by
  decide +kernel
def t199755 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t199755_ok : checkTreeNode 12 85 14 [3,1,10,0,5,12,9,7,0,6,2] [13] [] t199755 = true := by
  decide +kernel
def t199754 : CertTree := (.conflictDup 1 5 7 11)
theorem t199754_ok : checkTreeNode 12 85 14 [3,1,10,12,5,0,9,7,13,6,2] [] [] t199754 = true := by
  decide +kernel
def t199753 : CertTree := (.conflictDup 2 4 5 7)
theorem t199753_ok : checkTreeNode 12 85 14 [3,1,10,12,5,13,9,7,0,6,2] [] [] t199753 = true := by
  decide +kernel
def t199752 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t199752_ok : checkTreeNode 12 85 14 [3,1,10,12,5,0,9,7,0,6,2] [13] [] t199752 = true := by
  decide +kernel
def t199751 : CertTree := (.conflictDup 5 7 8 10)
theorem t199751_ok : checkTreeNode 12 85 14 [3,1,11,0,5,9,10,7,13,6,2] [] [] t199751 = true := by
  decide +kernel
def t199750 : CertTree := (.conflictDup 2 4 4 7)
theorem t199750_ok : checkTreeNode 12 85 14 [3,1,11,13,5,9,10,7,0,6,2] [] [] t199750 = true := by
  decide +kernel
def t199749 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t199749_ok : checkTreeNode 12 85 14 [3,1,11,0,5,9,10,7,0,6,2] [13] [] t199749 = true := by
  decide +kernel
def t182476 : CertTree := (.branch false t199771 [(2,t199772),(4,t199773)])
theorem t182476_ok : checkTreeNode 12 85 13 [3,1,0,6,0,5,7,11,9,8,2] [] [] t182476 = true := by
  dsimp only [t182476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199771_ok,t199772_ok,t199773_ok]
  decide +kernel
def t182475 : CertTree := (.branch false t199768 [(2,t199769),(8,t199770)])
theorem t182475_ok : checkTreeNode 12 85 13 [3,1,0,6,9,5,7,11,0,8,2] [] [] t182475 = true := by
  dsimp only [t182475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199768_ok,t199769_ok,t199770_ok]
  decide +kernel
def t182474 : CertTree := (.branch false t199765 [(2,t199766),(7,t199767)])
theorem t182474_ok : checkTreeNode 12 85 13 [3,1,0,6,10,5,7,0,8,9,2] [] [] t182474 = true := by
  dsimp only [t182474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199765_ok,t199766_ok,t199767_ok]
  decide +kernel
def t182473 : CertTree := (.advance 3 5 t199764)
theorem t182473_ok : checkTreeNode 12 85 13 [3,1,0,6,7,5,0,11,9,8,2] [] [] t182473 = true := by
  dsimp only [t182473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199764_ok]
  decide +kernel
def t182472 : CertTree := (.advance 3 5 t199763)
theorem t182472_ok : checkTreeNode 12 85 13 [3,1,0,6,7,5,11,0,9,8,2] [] [] t182472 = true := by
  dsimp only [t182472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199763_ok]
  decide +kernel
def t182471 : CertTree := (.advance 3 5 t199762)
theorem t182471_ok : checkTreeNode 12 85 13 [3,1,0,6,7,5,0,9,11,8,2] [] [] t182471 = true := by
  dsimp only [t182471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199762_ok]
  decide +kernel
def t182470 : CertTree := (.advance 3 5 t199761)
theorem t182470_ok : checkTreeNode 12 85 13 [3,1,0,6,7,5,10,0,8,9,2] [] [] t182470 = true := by
  dsimp only [t182470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199761_ok]
  decide +kernel
def t182469 : CertTree := (.conflictDup 4 6 7 9)
theorem t182469_ok : checkTreeNode 12 85 13 [3,1,0,11,5,12,9,10,7,6,2] [] [] t182469 = true := by
  decide +kernel
def t182468 : CertTree := (.conflictDup 1 3 8 10)
theorem t182468_ok : checkTreeNode 12 85 13 [3,1,12,11,5,0,9,10,7,6,2] [] [] t182468 = true := by
  decide +kernel
def t182467 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182467_ok : checkTreeNode 12 85 13 [3,1,0,11,5,0,9,10,7,6,2] [12] [] t182467 = true := by
  decide +kernel
def t182466 : CertTree := (.conflictDup 3 6 7 10)
theorem t182466_ok : checkTreeNode 12 85 13 [3,1,0,11,5,9,10,12,7,6,2] [] [] t182466 = true := by
  decide +kernel
def t182465 : CertTree := (.conflictDup 1 3 8 10)
theorem t182465_ok : checkTreeNode 12 85 13 [3,1,12,11,5,9,10,0,7,6,2] [] [] t182465 = true := by
  decide +kernel
def t182464 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t182464_ok : checkTreeNode 12 85 13 [3,1,0,11,5,9,10,0,7,6,2] [12] [] t182464 = true := by
  decide +kernel
def t182463 : CertTree := (.conflictDup 5 7 7 10)
theorem t182463_ok : checkTreeNode 12 85 13 [3,1,0,9,5,12,11,10,7,6,2] [] [] t182463 = true := by
  decide +kernel
def t182462 : CertTree := (.conflictDup 1 3 8 10)
theorem t182462_ok : checkTreeNode 12 85 13 [3,1,12,9,5,0,11,10,7,6,2] [] [] t182462 = true := by
  decide +kernel
def t182461 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182461_ok : checkTreeNode 12 85 13 [3,1,0,9,5,0,11,10,7,6,2] [12] [] t182461 = true := by
  decide +kernel
def t182460 : CertTree := (.conflictDup 3 6 7 11)
theorem t182460_ok : checkTreeNode 12 85 13 [3,1,0,9,5,12,10,11,7,6,2] [] [] t182460 = true := by
  decide +kernel
def t182459 : CertTree := (.conflictDup 1 3 8 10)
theorem t182459_ok : checkTreeNode 12 85 13 [3,1,12,9,5,0,10,11,7,6,2] [] [] t182459 = true := by
  decide +kernel
def t182458 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182458_ok : checkTreeNode 12 85 13 [3,1,0,9,5,0,10,11,7,6,2] [12] [] t182458 = true := by
  decide +kernel
def t182457 : CertTree := (.conflictDup 3 6 7 10)
theorem t182457_ok : checkTreeNode 12 85 13 [3,1,0,9,5,11,10,12,7,6,2] [] [] t182457 = true := by
  decide +kernel
def t182456 : CertTree := (.conflictDup 1 3 8 10)
theorem t182456_ok : checkTreeNode 12 85 13 [3,1,12,9,5,11,10,0,7,6,2] [] [] t182456 = true := by
  decide +kernel
def t182455 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t182455_ok : checkTreeNode 12 85 13 [3,1,0,9,5,11,10,0,7,6,2] [12] [] t182455 = true := by
  decide +kernel
def t182454 : CertTree := (.conflictDup 4 6 8 10)
theorem t182454_ok : checkTreeNode 12 85 13 [3,1,0,10,5,12,9,7,11,6,2] [] [] t182454 = true := by
  decide +kernel
def t182453 : CertTree := (.conflictDup 0 4 7 11)
theorem t182453_ok : checkTreeNode 12 85 13 [3,1,12,10,5,0,9,7,11,6,2] [] [] t182453 = true := by
  decide +kernel
def t182452 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182452_ok : checkTreeNode 12 85 13 [3,1,0,10,5,0,9,7,11,6,2] [12] [] t182452 = true := by
  decide +kernel
def t182451 : CertTree := (.branch false t199758 [(3,t199759),(5,t199760)])
theorem t182451_ok : checkTreeNode 12 85 13 [3,1,10,0,5,0,9,7,12,6,2] [] [] t182451 = true := by
  dsimp only [t182451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199758_ok,t199759_ok,t199760_ok]
  decide +kernel
def t182450 : CertTree := (.branch false t199755 [(3,t199756),(8,t199757)])
theorem t182450_ok : checkTreeNode 12 85 13 [3,1,10,0,5,12,9,7,0,6,2] [] [] t182450 = true := by
  dsimp only [t182450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199755_ok,t199756_ok,t199757_ok]
  decide +kernel
def t182449 : CertTree := (.branch false t199752 [(5,t199753),(8,t199754)])
theorem t182449_ok : checkTreeNode 12 85 13 [3,1,10,12,5,0,9,7,0,6,2] [] [] t182449 = true := by
  dsimp only [t182449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199752_ok,t199753_ok,t199754_ok]
  decide +kernel
def t182448 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t182448_ok : checkTreeNode 12 85 13 [3,1,10,0,5,0,9,7,0,6,2] [12] [] t182448 = true := by
  decide +kernel
def t182447 : CertTree := (.conflictDup 3 6 7 10)
theorem t182447_ok : checkTreeNode 12 85 13 [3,1,0,11,5,9,10,7,12,6,2] [] [] t182447 = true := by
  decide +kernel
def t182446 : CertTree := (.conflictDup 1 4 4 7)
theorem t182446_ok : checkTreeNode 12 85 13 [3,1,12,11,5,9,10,7,0,6,2] [] [] t182446 = true := by
  decide +kernel
def t182445 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182445_ok : checkTreeNode 12 85 13 [3,1,0,11,5,9,10,7,0,6,2] [12] [] t182445 = true := by
  decide +kernel
def t182444 : CertTree := (.branch false t199749 [(3,t199750),(8,t199751)])
theorem t182444_ok : checkTreeNode 12 85 13 [3,1,11,0,5,9,10,7,0,6,2] [] [] t182444 = true := by
  dsimp only [t182444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199749_ok,t199750_ok,t199751_ok]
  decide +kernel
def t182443 : CertTree := (.conflictDup 5 7 8 11)
theorem t182443_ok : checkTreeNode 12 85 13 [3,1,0,10,5,9,11,7,12,6,2] [] [] t182443 = true := by
  decide +kernel
def t182442 : CertTree := (.conflictDup 2 5 5 8)
theorem t182442_ok : checkTreeNode 12 85 13 [3,1,12,10,5,9,11,7,0,6,2] [] [] t182442 = true := by
  decide +kernel
def t182441 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182441_ok : checkTreeNode 12 85 13 [3,1,0,10,5,9,11,7,0,6,2] [12] [] t182441 = true := by
  decide +kernel
def t182440 : CertTree := (.conflictDup 3 6 7 10)
theorem t182440_ok : checkTreeNode 12 85 13 [3,1,0,9,5,11,10,7,12,6,2] [] [] t182440 = true := by
  decide +kernel
def t182439 : CertTree := (.conflictDup 2 4 5 7)
theorem t182439_ok : checkTreeNode 12 85 13 [3,1,12,9,5,11,10,7,0,6,2] [] [] t182439 = true := by
  decide +kernel
def t182438 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182438_ok : checkTreeNode 12 85 13 [3,1,0,9,5,11,10,7,0,6,2] [12] [] t182438 = true := by
  decide +kernel
def t182437 : CertTree := (.conflictDup 6 8 8 10)
theorem t182437_ok : checkTreeNode 12 85 13 [3,1,0,9,5,10,11,7,12,6,2] [] [] t182437 = true := by
  decide +kernel
def t182436 : CertTree := (.conflictDup 2 4 5 7)
theorem t182436_ok : checkTreeNode 12 85 13 [3,1,12,9,5,10,11,7,0,6,2] [] [] t182436 = true := by
  decide +kernel
def t182435 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182435_ok : checkTreeNode 12 85 13 [3,1,0,9,5,10,11,7,0,6,2] [12] [] t182435 = true := by
  decide +kernel
def t152227 : CertTree := (.advance 5 7 t182476)
theorem t152227_ok : checkTreeNode 12 85 12 [3,1,0,6,0,5,7,11,9,8,2] [] [] t152227 = true := by
  dsimp only [t152227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182476_ok]
  decide +kernel
def t152226 : CertTree := (.conflictDup 3 5 8 10)
theorem t152226_ok : checkTreeNode 12 85 12 [3,1,0,6,11,5,7,0,9,8,2] [] [] t152226 = true := by
  decide +kernel
def t152225 : CertTree := (.conflictDup 2 4 8 10)
theorem t152225_ok : checkTreeNode 12 85 12 [3,1,11,6,0,5,7,0,9,8,2] [] [] t152225 = true := by
  decide +kernel
def t152224 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t152224_ok : checkTreeNode 12 85 12 [3,1,0,6,0,5,7,0,9,8,2] [11] [] t152224 = true := by
  decide +kernel
def t152223 : CertTree := (.conflictDup 5 8 8 11)
theorem t152223_ok : checkTreeNode 12 85 12 [3,1,0,6,0,5,7,9,11,8,2] [] [] t152223 = true := by
  decide +kernel
def t152222 : CertTree := (.conflictDup 4 6 6 8)
theorem t152222_ok : checkTreeNode 12 85 12 [3,1,0,6,11,5,7,9,0,8,2] [] [] t152222 = true := by
  decide +kernel
def t152221 : CertTree := (.conflictDup 0 4 5 8)
theorem t152221_ok : checkTreeNode 12 85 12 [3,1,11,6,0,5,7,9,0,8,2] [] [] t152221 = true := by
  decide +kernel
def t152220 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t152220_ok : checkTreeNode 12 85 12 [3,1,0,6,0,5,7,9,0,8,2] [11] [] t152220 = true := by
  decide +kernel
def t152219 : CertTree := (.conflictDup 4 7 8 11)
theorem t152219_ok : checkTreeNode 12 85 12 [3,1,0,6,9,5,7,0,11,8,2] [] [] t152219 = true := by
  decide +kernel
def t152218 : CertTree := (.advance 5 7 t182475)
theorem t152218_ok : checkTreeNode 12 85 12 [3,1,0,6,9,5,7,11,0,8,2] [] [] t152218 = true := by
  dsimp only [t152218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182475_ok]
  decide +kernel
def t152217 : CertTree := (.conflictDup 1 3 5 7)
theorem t152217_ok : checkTreeNode 12 85 12 [3,1,11,6,9,5,7,0,0,8,2] [] [] t152217 = true := by
  decide +kernel
def t152216 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152216_ok : checkTreeNode 12 85 12 [3,1,0,6,9,5,7,0,0,8,2] [11] [] t152216 = true := by
  decide +kernel
def t152215 : CertTree := (.advance 5 7 t182474)
theorem t152215_ok : checkTreeNode 12 85 12 [3,1,0,6,10,5,7,0,8,9,2] [] [] t152215 = true := by
  dsimp only [t152215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182474_ok]
  decide +kernel
def t152214 : CertTree := (.advance 4 6 t182473)
theorem t152214_ok : checkTreeNode 12 85 12 [3,1,0,6,7,5,0,11,9,8,2] [] [] t152214 = true := by
  dsimp only [t152214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182473_ok]
  decide +kernel
def t152213 : CertTree := (.advance 4 6 t182472)
theorem t152213_ok : checkTreeNode 12 85 12 [3,1,0,6,7,5,11,0,9,8,2] [] [] t152213 = true := by
  dsimp only [t152213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182472_ok]
  decide +kernel
def t152212 : CertTree := (.conflictDup 2 4 8 10)
theorem t152212_ok : checkTreeNode 12 85 12 [3,1,11,6,7,5,0,0,9,8,2] [] [] t152212 = true := by
  decide +kernel
def t152211 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t152211_ok : checkTreeNode 12 85 12 [3,1,0,6,7,5,0,0,9,8,2] [11] [] t152211 = true := by
  decide +kernel
def t152210 : CertTree := (.advance 4 6 t182471)
theorem t152210_ok : checkTreeNode 12 85 12 [3,1,0,6,7,5,0,9,11,8,2] [] [] t152210 = true := by
  dsimp only [t152210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182471_ok]
  decide +kernel
def t152209 : CertTree := (.dual 9997 [(833,p 0xb96940b49c4a4c34618830c2),(1667,p 0x4a52)] [])
theorem t152209_ok : checkTreeNode 12 85 12 [3,1,0,6,7,5,11,9,0,8,2] [] [] t152209 = true := by
  decide +kernel
def t152208 : CertTree := (.conflictDup 1 3 4 6)
theorem t152208_ok : checkTreeNode 12 85 12 [3,1,11,6,7,5,0,9,0,8,2] [] [] t152208 = true := by
  decide +kernel
def t152207 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t152207_ok : checkTreeNode 12 85 12 [3,1,0,6,7,5,0,9,0,8,2] [11] [] t152207 = true := by
  decide +kernel
def t152206 : CertTree := (.conflictDup 4 7 8 11)
theorem t152206_ok : checkTreeNode 12 85 12 [3,1,0,6,7,5,9,0,11,8,2] [] [] t152206 = true := by
  decide +kernel
def t152205 : CertTree := (.dual 9997 [(714,p 0x172d2816938a4984a4a3c718830c2),(1429,p 0x4a52)] [])
theorem t152205_ok : checkTreeNode 12 85 12 [3,1,0,6,7,5,9,11,0,8,2] [] [] t152205 = true := by
  decide +kernel
def t152204 : CertTree := (.conflictDup 0 4 4 7)
theorem t152204_ok : checkTreeNode 12 85 12 [3,1,11,6,7,5,9,0,0,8,2] [] [] t152204 = true := by
  decide +kernel
def t152203 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152203_ok : checkTreeNode 12 85 12 [3,1,0,6,7,5,9,0,0,8,2] [11] [] t152203 = true := by
  decide +kernel
def t152202 : CertTree := (.advance 4 6 t182470)
theorem t152202_ok : checkTreeNode 12 85 12 [3,1,0,6,7,5,10,0,8,9,2] [] [] t152202 = true := by
  dsimp only [t152202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182470_ok]
  decide +kernel
def t152201 : CertTree := (.conflictDup 4 6 7 9)
theorem t152201_ok : checkTreeNode 12 85 12 [3,1,0,0,5,11,10,9,7,6,2] [] [] t152201 = true := by
  decide +kernel
def t152200 : CertTree := (.conflictDup 3 5 7 9)
theorem t152200_ok : checkTreeNode 12 85 12 [3,1,0,11,5,0,10,9,7,6,2] [] [] t152200 = true := by
  decide +kernel
def t152199 : CertTree := (.conflictDup 0 3 8 11)
theorem t152199_ok : checkTreeNode 12 85 12 [3,1,11,0,5,0,10,9,7,6,2] [] [] t152199 = true := by
  decide +kernel
def t152198 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t152198_ok : checkTreeNode 12 85 12 [3,1,0,0,5,0,10,9,7,6,2] [11] [] t152198 = true := by
  decide +kernel
def t152197 : CertTree := (.conflictDup 4 7 7 11)
theorem t152197_ok : checkTreeNode 12 85 12 [3,1,0,0,5,11,9,10,7,6,2] [] [] t152197 = true := by
  decide +kernel
def t152196 : CertTree := (.branch false t182467 [(2,t182468),(5,t182469)])
theorem t152196_ok : checkTreeNode 12 85 12 [3,1,0,11,5,0,9,10,7,6,2] [] [] t152196 = true := by
  dsimp only [t152196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182467_ok,t182468_ok,t182469_ok]
  decide +kernel
def t152195 : CertTree := (.conflictDup 0 3 8 11)
theorem t152195_ok : checkTreeNode 12 85 12 [3,1,11,0,5,0,9,10,7,6,2] [] [] t152195 = true := by
  decide +kernel
def t152194 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t152194_ok : checkTreeNode 12 85 12 [3,1,0,0,5,0,9,10,7,6,2] [11] [] t152194 = true := by
  decide +kernel
def t152193 : CertTree := (.conflictDup 4 7 7 11)
theorem t152193_ok : checkTreeNode 12 85 12 [3,1,0,0,5,9,11,10,7,6,2] [] [] t152193 = true := by
  decide +kernel
def t152192 : CertTree := (.conflictDup 3 6 7 11)
theorem t152192_ok : checkTreeNode 12 85 12 [3,1,0,11,5,9,0,10,7,6,2] [] [] t152192 = true := by
  decide +kernel
def t152191 : CertTree := (.conflictDup 0 3 8 11)
theorem t152191_ok : checkTreeNode 12 85 12 [3,1,11,0,5,9,0,10,7,6,2] [] [] t152191 = true := by
  decide +kernel
def t152190 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t152190_ok : checkTreeNode 12 85 12 [3,1,0,0,5,9,0,10,7,6,2] [11] [] t152190 = true := by
  decide +kernel
def t152189 : CertTree := (.conflictDup 4 7 7 10)
theorem t152189_ok : checkTreeNode 12 85 12 [3,1,0,0,5,9,10,11,7,6,2] [] [] t152189 = true := by
  decide +kernel
def t152188 : CertTree := (.branch false t182464 [(2,t182465),(7,t182466)])
theorem t152188_ok : checkTreeNode 12 85 12 [3,1,0,11,5,9,10,0,7,6,2] [] [] t152188 = true := by
  dsimp only [t152188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182464_ok,t182465_ok,t182466_ok]
  decide +kernel
def t152187 : CertTree := (.conflictDup 0 3 8 11)
theorem t152187_ok : checkTreeNode 12 85 12 [3,1,11,0,5,9,10,0,7,6,2] [] [] t152187 = true := by
  decide +kernel
def t152186 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t152186_ok : checkTreeNode 12 85 12 [3,1,0,0,5,9,10,0,7,6,2] [11] [] t152186 = true := by
  decide +kernel
def t152185 : CertTree := (.branch false t182461 [(2,t182462),(5,t182463)])
theorem t152185_ok : checkTreeNode 12 85 12 [3,1,0,9,5,0,11,10,7,6,2] [] [] t152185 = true := by
  dsimp only [t152185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182461_ok,t182462_ok,t182463_ok]
  decide +kernel
def t152184 : CertTree := (.conflictDup 3 6 7 11)
theorem t152184_ok : checkTreeNode 12 85 12 [3,1,0,9,5,11,0,10,7,6,2] [] [] t152184 = true := by
  decide +kernel
def t152183 : CertTree := (.conflictDup 0 3 8 11)
theorem t152183_ok : checkTreeNode 12 85 12 [3,1,11,9,5,0,0,10,7,6,2] [] [] t152183 = true := by
  decide +kernel
def t152182 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t152182_ok : checkTreeNode 12 85 12 [3,1,0,9,5,0,0,10,7,6,2] [11] [] t152182 = true := by
  decide +kernel
def t152181 : CertTree := (.branch false t182458 [(2,t182459),(5,t182460)])
theorem t152181_ok : checkTreeNode 12 85 12 [3,1,0,9,5,0,10,11,7,6,2] [] [] t152181 = true := by
  dsimp only [t152181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182458_ok,t182459_ok,t182460_ok]
  decide +kernel
def t152180 : CertTree := (.branch false t182455 [(2,t182456),(7,t182457)])
theorem t152180_ok : checkTreeNode 12 85 12 [3,1,0,9,5,11,10,0,7,6,2] [] [] t152180 = true := by
  dsimp only [t152180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182455_ok,t182456_ok,t182457_ok]
  decide +kernel
def t152179 : CertTree := (.conflictDup 0 3 8 11)
theorem t152179_ok : checkTreeNode 12 85 12 [3,1,11,9,5,0,10,0,7,6,2] [] [] t152179 = true := by
  decide +kernel
def t152178 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t152178_ok : checkTreeNode 12 85 12 [3,1,0,9,5,0,10,0,7,6,2] [11] [] t152178 = true := by
  decide +kernel
def t152177 : CertTree := (.conflictDup 5 7 8 11)
theorem t152177_ok : checkTreeNode 12 85 12 [3,1,0,0,5,10,9,7,11,6,2] [] [] t152177 = true := by
  decide +kernel
def t152176 : CertTree := (.conflictDup 3 5 6 8)
theorem t152176_ok : checkTreeNode 12 85 12 [3,1,0,11,5,10,9,7,0,6,2] [] [] t152176 = true := by
  decide +kernel
def t152175 : CertTree := (.conflictDup 0 3 4 6)
theorem t152175_ok : checkTreeNode 12 85 12 [3,1,11,0,5,10,9,7,0,6,2] [] [] t152175 = true := by
  decide +kernel
def t152174 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t152174_ok : checkTreeNode 12 85 12 [3,1,0,0,5,10,9,7,0,6,2] [11] [] t152174 = true := by
  decide +kernel
def t152173 : CertTree := (.branch false t182452 [(2,t182453),(5,t182454)])
theorem t152173_ok : checkTreeNode 12 85 12 [3,1,0,10,5,0,9,7,11,6,2] [] [] t152173 = true := by
  dsimp only [t152173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182452_ok,t182453_ok,t182454_ok]
  decide +kernel
def t152172 : CertTree := (.conflictDup 4 6 6 8)
theorem t152172_ok : checkTreeNode 12 85 12 [3,1,0,10,5,11,9,7,0,6,2] [] [] t152172 = true := by
  decide +kernel
def t152171 : CertTree := (.conflictDup 0 3 3 5)
theorem t152171_ok : checkTreeNode 12 85 12 [3,1,11,10,5,0,9,7,0,6,2] [] [] t152171 = true := by
  decide +kernel
def t152170 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t152170_ok : checkTreeNode 12 85 12 [3,1,0,10,5,0,9,7,0,6,2] [11] [] t152170 = true := by
  decide +kernel
def t152169 : CertTree := (.branch false t182448 [(3,t182449),(5,t182450),(8,t182451)])
theorem t152169_ok : checkTreeNode 12 85 12 [3,1,10,0,5,0,9,7,0,6,2] [] [] t152169 = true := by
  dsimp only [t152169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182448_ok,t182449_ok,t182450_ok,t182451_ok]
  decide +kernel
def t152168 : CertTree := (.conflictDup 6 8 8 11)
theorem t152168_ok : checkTreeNode 12 85 12 [3,1,0,0,5,9,11,7,10,6,2] [] [] t152168 = true := by
  decide +kernel
def t152167 : CertTree := (.conflictDup 3 5 8 10)
theorem t152167_ok : checkTreeNode 12 85 12 [3,1,0,11,5,9,0,7,10,6,2] [] [] t152167 = true := by
  decide +kernel
def t152166 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t152166_ok : checkTreeNode 12 85 12 [3,1,11,0,5,9,0,7,10,6,2] [] [] t152166 = true := by
  decide +kernel
def t152165 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t152165_ok : checkTreeNode 12 85 12 [3,1,0,0,5,9,0,7,10,6,2] [11] [] t152165 = true := by
  decide +kernel
def t152164 : CertTree := (.conflictDup 5 7 8 11)
theorem t152164_ok : checkTreeNode 12 85 12 [3,1,0,0,5,9,10,7,11,6,2] [] [] t152164 = true := by
  decide +kernel
def t152163 : CertTree := (.branch false t182445 [(2,t182446),(8,t182447)])
theorem t152163_ok : checkTreeNode 12 85 12 [3,1,0,11,5,9,10,7,0,6,2] [] [] t152163 = true := by
  dsimp only [t152163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182445_ok,t182446_ok,t182447_ok]
  decide +kernel
def t152162 : CertTree := (.advance 1 3 t182444)
theorem t152162_ok : checkTreeNode 12 85 12 [3,1,11,0,5,9,10,7,0,6,2] [] [] t152162 = true := by
  dsimp only [t152162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182444_ok]
  decide +kernel
def t152161 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t152161_ok : checkTreeNode 12 85 12 [3,1,0,0,5,9,10,7,0,6,2] [11] [] t152161 = true := by
  decide +kernel
def t152160 : CertTree := (.conflictDup 3 6 7 10)
theorem t152160_ok : checkTreeNode 12 85 12 [3,1,0,10,5,9,0,7,11,6,2] [] [] t152160 = true := by
  decide +kernel
def t152159 : CertTree := (.branch false t182441 [(2,t182442),(8,t182443)])
theorem t152159_ok : checkTreeNode 12 85 12 [3,1,0,10,5,9,11,7,0,6,2] [] [] t152159 = true := by
  dsimp only [t152159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182441_ok,t182442_ok,t182443_ok]
  decide +kernel
def t152158 : CertTree := (.conflictDup 0 3 3 5)
theorem t152158_ok : checkTreeNode 12 85 12 [3,1,11,10,5,9,0,7,0,6,2] [] [] t152158 = true := by
  decide +kernel
def t152157 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t152157_ok : checkTreeNode 12 85 12 [3,1,0,10,5,9,0,7,0,6,2] [11] [] t152157 = true := by
  decide +kernel
def t152156 : CertTree := (.conflictDup 6 8 8 11)
theorem t152156_ok : checkTreeNode 12 85 12 [3,1,0,9,5,0,11,7,10,6,2] [] [] t152156 = true := by
  decide +kernel
def t152155 : CertTree := (.conflictDup 4 6 8 10)
theorem t152155_ok : checkTreeNode 12 85 12 [3,1,0,9,5,11,0,7,10,6,2] [] [] t152155 = true := by
  decide +kernel
def t152154 : CertTree := (.conflictDup 2 5 7 11)
theorem t152154_ok : checkTreeNode 12 85 12 [3,1,11,9,5,0,0,7,10,6,2] [] [] t152154 = true := by
  decide +kernel
def t152153 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t152153_ok : checkTreeNode 12 85 12 [3,1,0,9,5,0,0,7,10,6,2] [11] [] t152153 = true := by
  decide +kernel
def t152152 : CertTree := (.conflictDup 6 8 8 10)
theorem t152152_ok : checkTreeNode 12 85 12 [3,1,0,9,5,0,10,7,11,6,2] [] [] t152152 = true := by
  decide +kernel
def t152151 : CertTree := (.branch false t182438 [(2,t182439),(8,t182440)])
theorem t152151_ok : checkTreeNode 12 85 12 [3,1,0,9,5,11,10,7,0,6,2] [] [] t152151 = true := by
  dsimp only [t152151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182438_ok,t182439_ok,t182440_ok]
  decide +kernel
def t152150 : CertTree := (.dual 10003 [(714,p 0x5cb4a04a4e4483143988),(715,p 0x5cb4a04a4e4473143188)] [])
theorem t152150_ok : checkTreeNode 12 85 12 [3,1,11,9,5,0,10,7,0,6,2] [] [] t152150 = true := by
  decide +kernel
def t152149 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t152149_ok : checkTreeNode 12 85 12 [3,1,0,9,5,0,10,7,0,6,2] [11] [] t152149 = true := by
  decide +kernel
def t152148 : CertTree := (.conflictDup 3 6 7 10)
theorem t152148_ok : checkTreeNode 12 85 12 [3,1,0,9,5,10,0,7,11,6,2] [] [] t152148 = true := by
  decide +kernel
def t152147 : CertTree := (.branch false t182435 [(2,t182436),(8,t182437)])
theorem t152147_ok : checkTreeNode 12 85 12 [3,1,0,9,5,10,11,7,0,6,2] [] [] t152147 = true := by
  dsimp only [t152147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182435_ok,t182436_ok,t182437_ok]
  decide +kernel
def t152146 : CertTree := (.conflictDup 0 3 4 6)
theorem t152146_ok : checkTreeNode 12 85 12 [3,1,11,9,5,10,0,7,0,6,2] [] [] t152146 = true := by
  decide +kernel
def t152145 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t152145_ok : checkTreeNode 12 85 12 [3,1,0,9,5,10,0,7,0,6,2] [11] [] t152145 = true := by
  decide +kernel
def t112516 : CertTree := (.branch false t152224 [(2,t152225),(4,t152226),(7,t152227)])
theorem t112516_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,7,0,9,8,2] [] [] t112516 = true := by
  dsimp only [t112516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152224_ok,t152225_ok,t152226_ok,t152227_ok]
  decide +kernel
def t112515 : CertTree := (.branch false t152220 [(2,t152221),(4,t152222),(8,t152223)])
theorem t112515_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,7,9,0,8,2] [] [] t112515 = true := by
  dsimp only [t112515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152220_ok,t152221_ok,t152222_ok,t152223_ok]
  decide +kernel
def t112514 : CertTree := (.branch false t152216 [(2,t152217),(7,t152218),(8,t152219)])
theorem t112514_ok : checkTreeNode 12 85 11 [3,1,0,6,9,5,7,0,0,8,2] [] [] t112514 = true := by
  dsimp only [t112514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152216_ok,t152217_ok,t152218_ok,t152219_ok]
  decide +kernel
def t112513 : CertTree := (.conflictDup 6 8 8 10)
theorem t112513_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,7,10,8,9,2] [] [] t112513 = true := by
  decide +kernel
def t112512 : CertTree := (.advance 9 11 t152215)
theorem t112512_ok : checkTreeNode 12 85 11 [3,1,0,6,10,5,7,0,8,9,2] [] [] t112512 = true := by
  dsimp only [t112512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152215_ok]
  decide +kernel
def t112511 : CertTree := (.conflictDup 1 3 9 11)
theorem t112511_ok : checkTreeNode 12 85 11 [3,1,10,6,0,5,7,0,8,9,2] [] [] t112511 = true := by
  decide +kernel
def t112510 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t112510_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,7,0,8,9,2] [10] [] t112510 = true := by
  decide +kernel
def t112509 : CertTree := (.conflictDup 5 7 9 11)
theorem t112509_ok : checkTreeNode 12 85 11 [3,1,0,6,9,5,7,0,8,10,2] [] [] t112509 = true := by
  decide +kernel
def t112508 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t112508_ok : checkTreeNode 12 85 11 [3,1,0,6,9,5,7,10,8,0,2] [] [] t112508 = true := by
  decide +kernel
def t112507 : CertTree := (.conflictDup 0 3 4 6)
theorem t112507_ok : checkTreeNode 12 85 11 [3,1,10,6,9,5,7,0,8,0,2] [] [] t112507 = true := by
  decide +kernel
def t112506 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112506_ok : checkTreeNode 12 85 11 [3,1,0,6,9,5,7,0,8,0,2] [10] [] t112506 = true := by
  decide +kernel
def t112505 : CertTree := (.dual 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] [])
theorem t112505_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,7,8,10,9,2] [] [] t112505 = true := by
  decide +kernel
def t112504 : CertTree := (.conflictDup 4 6 6 8)
theorem t112504_ok : checkTreeNode 12 85 11 [3,1,0,6,10,5,7,8,0,9,2] [] [] t112504 = true := by
  decide +kernel
def t112503 : CertTree := (.conflictDup 1 3 9 11)
theorem t112503_ok : checkTreeNode 12 85 11 [3,1,10,6,0,5,7,8,0,9,2] [] [] t112503 = true := by
  decide +kernel
def t112502 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t112502_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,7,8,0,9,2] [10] [] t112502 = true := by
  decide +kernel
def t112501 : CertTree := (.conflictDup 3 6 8 10)
theorem t112501_ok : checkTreeNode 12 85 11 [3,1,0,6,8,5,7,0,10,9,2] [] [] t112501 = true := by
  decide +kernel
def t112500 : CertTree := (.dual 9998 [(556,p 0x172d2816938b4984a4a34618830c2),(277,p 0xb96940b49c4a4c34618830c2)] [])
theorem t112500_ok : checkTreeNode 12 85 11 [3,1,0,6,8,5,7,10,0,9,2] [] [] t112500 = true := by
  decide +kernel
def t112499 : CertTree := (.conflictDup 1 3 9 11)
theorem t112499_ok : checkTreeNode 12 85 11 [3,1,10,6,8,5,7,0,0,9,2] [] [] t112499 = true := by
  decide +kernel
def t112498 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t112498_ok : checkTreeNode 12 85 11 [3,1,0,6,8,5,7,0,0,9,2] [10] [] t112498 = true := by
  decide +kernel
def t112497 : CertTree := (.branch false t152211 [(2,t152212),(6,t152213),(7,t152214)])
theorem t112497_ok : checkTreeNode 12 85 11 [3,1,0,6,7,5,0,0,9,8,2] [] [] t112497 = true := by
  dsimp only [t112497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152211_ok,t152212_ok,t152213_ok,t152214_ok]
  decide +kernel
def t112496 : CertTree := (.branch false t152207 [(2,t152208),(6,t152209),(8,t152210)])
theorem t112496_ok : checkTreeNode 12 85 11 [3,1,0,6,7,5,0,9,0,8,2] [] [] t112496 = true := by
  dsimp only [t112496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152207_ok,t152208_ok,t152209_ok,t152210_ok]
  decide +kernel
def t112495 : CertTree := (.branch false t152203 [(2,t152204),(7,t152205),(8,t152206)])
theorem t112495_ok : checkTreeNode 12 85 11 [3,1,0,6,7,5,9,0,0,8,2] [] [] t112495 = true := by
  dsimp only [t112495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152203_ok,t152204_ok,t152205_ok,t152206_ok]
  decide +kernel
def t112494 : CertTree := (.conflictDup 3 6 7 9)
theorem t112494_ok : checkTreeNode 12 85 11 [3,1,0,6,7,5,0,10,8,9,2] [] [] t112494 = true := by
  decide +kernel
def t112493 : CertTree := (.advance 9 11 t152202)
theorem t112493_ok : checkTreeNode 12 85 11 [3,1,0,6,7,5,10,0,8,9,2] [] [] t112493 = true := by
  dsimp only [t112493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152202_ok]
  decide +kernel
def t112492 : CertTree := (.conflictDup 1 3 9 11)
theorem t112492_ok : checkTreeNode 12 85 11 [3,1,10,6,7,5,0,0,8,9,2] [] [] t112492 = true := by
  decide +kernel
def t112491 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t112491_ok : checkTreeNode 12 85 11 [3,1,0,6,7,5,0,0,8,9,2] [10] [] t112491 = true := by
  decide +kernel
def t112490 : CertTree := (.conflictDup 4 6 9 11)
theorem t112490_ok : checkTreeNode 12 85 11 [3,1,0,6,7,5,0,9,8,10,2] [] [] t112490 = true := by
  decide +kernel
def t112489 : CertTree := (.dual 9998 [(769,p 0xb96a48b5205a8e34618830c2),(769,p 0xb52818c6),(2308,p 0x5294)] [])
theorem t112489_ok : checkTreeNode 12 85 11 [3,1,0,6,7,5,10,9,8,0,2] [] [] t112489 = true := by
  decide +kernel
def t112488 : CertTree := (.conflictDup 1 4 7 9)
theorem t112488_ok : checkTreeNode 12 85 11 [3,1,10,6,7,5,0,9,8,0,2] [] [] t112488 = true := by
  decide +kernel
def t112487 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t112487_ok : checkTreeNode 12 85 11 [3,1,0,6,7,5,0,9,8,0,2] [10] [] t112487 = true := by
  decide +kernel
def t112486 : CertTree := (.conflictDup 4 6 9 11)
theorem t112486_ok : checkTreeNode 12 85 11 [3,1,0,6,7,5,9,0,8,10,2] [] [] t112486 = true := by
  decide +kernel
def t112485 : CertTree := (.conflictDup 3 6 7 9)
theorem t112485_ok : checkTreeNode 12 85 11 [3,1,0,6,7,5,9,10,8,0,2] [] [] t112485 = true := by
  decide +kernel
def t112484 : CertTree := (.conflictDup 0 3 5 7)
theorem t112484_ok : checkTreeNode 12 85 11 [3,1,10,6,7,5,9,0,8,0,2] [] [] t112484 = true := by
  decide +kernel
def t112483 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112483_ok : checkTreeNode 12 85 11 [3,1,0,6,7,5,9,0,8,0,2] [10] [] t112483 = true := by
  decide +kernel
def t112482 : CertTree := (.conflictDup 3 6 7 9)
theorem t112482_ok : checkTreeNode 12 85 11 [3,1,0,6,7,5,0,8,10,9,2] [] [] t112482 = true := by
  decide +kernel
def t112481 : CertTree := (.conflictDup 3 6 6 8)
theorem t112481_ok : checkTreeNode 12 85 11 [3,1,0,6,7,5,10,8,0,9,2] [] [] t112481 = true := by
  decide +kernel
def t112480 : CertTree := (.conflictDup 1 3 9 11)
theorem t112480_ok : checkTreeNode 12 85 11 [3,1,10,6,7,5,0,8,0,9,2] [] [] t112480 = true := by
  decide +kernel
def t112479 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t112479_ok : checkTreeNode 12 85 11 [3,1,0,6,7,5,0,8,0,9,2] [10] [] t112479 = true := by
  decide +kernel
def t112478 : CertTree := (.conflictDup 4 6 9 11)
theorem t112478_ok : checkTreeNode 12 85 11 [3,1,0,6,7,5,0,8,9,10,2] [] [] t112478 = true := by
  decide +kernel
def t112477 : CertTree := (.conflictDup 3 6 6 8)
theorem t112477_ok : checkTreeNode 12 85 11 [3,1,0,6,7,5,10,8,9,0,2] [] [] t112477 = true := by
  decide +kernel
def t112476 : CertTree := (.conflictDup 1 4 7 9)
theorem t112476_ok : checkTreeNode 12 85 11 [3,1,10,6,7,5,0,8,9,0,2] [] [] t112476 = true := by
  decide +kernel
def t112475 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t112475_ok : checkTreeNode 12 85 11 [3,1,0,6,7,5,0,8,9,0,2] [10] [] t112475 = true := by
  decide +kernel
def t112474 : CertTree := (.branch false t152198 [(2,t152199),(3,t152200),(5,t152201)])
theorem t112474_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,10,9,7,6,2] [] [] t112474 = true := by
  dsimp only [t112474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152198_ok,t152199_ok,t152200_ok,t152201_ok]
  decide +kernel
def t112473 : CertTree := (.conflictDup 4 6 8 11)
theorem t112473_ok : checkTreeNode 12 85 11 [3,1,0,0,5,10,0,9,7,6,2] [] [] t112473 = true := by
  decide +kernel
def t112472 : CertTree := (.conflictDup 3 5 8 11)
theorem t112472_ok : checkTreeNode 12 85 11 [3,1,0,10,5,0,0,9,7,6,2] [] [] t112472 = true := by
  decide +kernel
def t112471 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t112471_ok : checkTreeNode 12 85 11 [3,1,10,0,5,0,0,9,7,6,2] [] [] t112471 = true := by
  decide +kernel
def t112470 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t112470_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,0,9,7,6,2] [10] [] t112470 = true := by
  decide +kernel
def t112469 : CertTree := (.branch false t152194 [(2,t152195),(3,t152196),(5,t152197)])
theorem t112469_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,9,10,7,6,2] [] [] t112469 = true := by
  dsimp only [t112469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152194_ok,t152195_ok,t152196_ok,t152197_ok]
  decide +kernel
def t112468 : CertTree := (.conflictDup 4 6 8 11)
theorem t112468_ok : checkTreeNode 12 85 11 [3,1,0,0,5,10,9,0,7,6,2] [] [] t112468 = true := by
  decide +kernel
def t112467 : CertTree := (.conflictDup 3 5 8 11)
theorem t112467_ok : checkTreeNode 12 85 11 [3,1,0,10,5,0,9,0,7,6,2] [] [] t112467 = true := by
  decide +kernel
def t112466 : CertTree := (.dual 2 [(1,p 0x42103463142908)] [])
theorem t112466_ok : checkTreeNode 12 85 11 [3,1,10,0,5,0,9,0,7,6,2] [] [] t112466 = true := by
  decide +kernel
def t112465 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t112465_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,9,0,7,6,2] [10] [] t112465 = true := by
  decide +kernel
def t112464 : CertTree := (.branch false t152190 [(2,t152191),(3,t152192),(6,t152193)])
theorem t112464_ok : checkTreeNode 12 85 11 [3,1,0,0,5,9,0,10,7,6,2] [] [] t112464 = true := by
  dsimp only [t112464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152190_ok,t152191_ok,t152192_ok,t152193_ok]
  decide +kernel
def t112463 : CertTree := (.branch false t152186 [(2,t152187),(3,t152188),(7,t152189)])
theorem t112463_ok : checkTreeNode 12 85 11 [3,1,0,0,5,9,10,0,7,6,2] [] [] t112463 = true := by
  dsimp only [t112463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152186_ok,t152187_ok,t152188_ok,t152189_ok]
  decide +kernel
def t112462 : CertTree := (.conflictDup 3 5 8 11)
theorem t112462_ok : checkTreeNode 12 85 11 [3,1,0,10,5,9,0,0,7,6,2] [] [] t112462 = true := by
  decide +kernel
def t112461 : CertTree := (.conflictDup 0 3 4 6)
theorem t112461_ok : checkTreeNode 12 85 11 [3,1,10,0,5,9,0,0,7,6,2] [] [] t112461 = true := by
  decide +kernel
def t112460 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t112460_ok : checkTreeNode 12 85 11 [3,1,0,0,5,9,0,0,7,6,2] [10] [] t112460 = true := by
  decide +kernel
def t112459 : CertTree := (.branch false t152182 [(2,t152183),(5,t152184),(6,t152185)])
theorem t112459_ok : checkTreeNode 12 85 11 [3,1,0,9,5,0,0,10,7,6,2] [] [] t112459 = true := by
  dsimp only [t112459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152182_ok,t152183_ok,t152184_ok,t152185_ok]
  decide +kernel
def t112458 : CertTree := (.branch false t152178 [(2,t152179),(5,t152180),(7,t152181)])
theorem t112458_ok : checkTreeNode 12 85 11 [3,1,0,9,5,0,10,0,7,6,2] [] [] t112458 = true := by
  dsimp only [t112458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152178_ok,t152179_ok,t152180_ok,t152181_ok]
  decide +kernel
def t112457 : CertTree := (.conflictDup 4 6 8 11)
theorem t112457_ok : checkTreeNode 12 85 11 [3,1,0,9,5,10,0,0,7,6,2] [] [] t112457 = true := by
  decide +kernel
def t112456 : CertTree := (.conflictDup 0 3 3 5)
theorem t112456_ok : checkTreeNode 12 85 11 [3,1,10,9,5,0,0,0,7,6,2] [] [] t112456 = true := by
  decide +kernel
def t112455 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t112455_ok : checkTreeNode 12 85 11 [3,1,0,9,5,0,0,0,7,6,2] [10] [] t112455 = true := by
  decide +kernel
def t112454 : CertTree := (.conflictDup 6 8 8 11)
theorem t112454_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,10,7,9,6,2] [] [] t112454 = true := by
  decide +kernel
def t112453 : CertTree := (.conflictDup 4 6 8 10)
theorem t112453_ok : checkTreeNode 12 85 11 [3,1,0,0,5,10,0,7,9,6,2] [] [] t112453 = true := by
  decide +kernel
def t112452 : CertTree := (.conflictDup 3 5 8 10)
theorem t112452_ok : checkTreeNode 12 85 11 [3,1,0,10,5,0,0,7,9,6,2] [] [] t112452 = true := by
  decide +kernel
def t112451 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t112451_ok : checkTreeNode 12 85 11 [3,1,10,0,5,0,0,7,9,6,2] [] [] t112451 = true := by
  decide +kernel
def t112450 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t112450_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,0,7,9,6,2] [10] [] t112450 = true := by
  decide +kernel
def t112449 : CertTree := (.conflictDup 6 8 8 10)
theorem t112449_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,9,7,10,6,2] [] [] t112449 = true := by
  decide +kernel
def t112448 : CertTree := (.branch false t152174 [(2,t152175),(3,t152176),(8,t152177)])
theorem t112448_ok : checkTreeNode 12 85 11 [3,1,0,0,5,10,9,7,0,6,2] [] [] t112448 = true := by
  dsimp only [t112448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152174_ok,t152175_ok,t152176_ok,t152177_ok]
  decide +kernel
def t112447 : CertTree := (.branch false t152170 [(2,t152171),(5,t152172),(8,t152173)])
theorem t112447_ok : checkTreeNode 12 85 11 [3,1,0,10,5,0,9,7,0,6,2] [] [] t112447 = true := by
  dsimp only [t112447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152170_ok,t152171_ok,t152172_ok,t152173_ok]
  decide +kernel
def t112446 : CertTree := (.advance 1 3 t152169)
theorem t112446_ok : checkTreeNode 12 85 11 [3,1,10,0,5,0,9,7,0,6,2] [] [] t112446 = true := by
  dsimp only [t112446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152169_ok]
  decide +kernel
def t112445 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t112445_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,9,7,0,6,2] [10] [] t112445 = true := by
  decide +kernel
def t112444 : CertTree := (.branch false t152165 [(2,t152166),(3,t152167),(6,t152168)])
theorem t112444_ok : checkTreeNode 12 85 11 [3,1,0,0,5,9,0,7,10,6,2] [] [] t112444 = true := by
  dsimp only [t112444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152165_ok,t152166_ok,t152167_ok,t152168_ok]
  decide +kernel
def t112443 : CertTree := (.branch false t152161 [(2,t152162),(3,t152163),(8,t152164)])
theorem t112443_ok : checkTreeNode 12 85 11 [3,1,0,0,5,9,10,7,0,6,2] [] [] t112443 = true := by
  dsimp only [t112443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152161_ok,t152162_ok,t152163_ok,t152164_ok]
  decide +kernel
def t112442 : CertTree := (.branch false t152157 [(2,t152158),(6,t152159),(8,t152160)])
theorem t112442_ok : checkTreeNode 12 85 11 [3,1,0,10,5,9,0,7,0,6,2] [] [] t112442 = true := by
  dsimp only [t112442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152157_ok,t152158_ok,t152159_ok,t152160_ok]
  decide +kernel
def t112441 : CertTree := (.conflictDup 0 3 4 6)
theorem t112441_ok : checkTreeNode 12 85 11 [3,1,10,0,5,9,0,7,0,6,2] [] [] t112441 = true := by
  decide +kernel
def t112440 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t112440_ok : checkTreeNode 12 85 11 [3,1,0,0,5,9,0,7,0,6,2] [10] [] t112440 = true := by
  decide +kernel
def t112439 : CertTree := (.branch false t152153 [(2,t152154),(5,t152155),(6,t152156)])
theorem t112439_ok : checkTreeNode 12 85 11 [3,1,0,9,5,0,0,7,10,6,2] [] [] t112439 = true := by
  dsimp only [t112439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152153_ok,t152154_ok,t152155_ok,t152156_ok]
  decide +kernel
def t112438 : CertTree := (.branch false t152149 [(2,t152150),(5,t152151),(8,t152152)])
theorem t112438_ok : checkTreeNode 12 85 11 [3,1,0,9,5,0,10,7,0,6,2] [] [] t112438 = true := by
  dsimp only [t112438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152149_ok,t152150_ok,t152151_ok,t152152_ok]
  decide +kernel
def t112437 : CertTree := (.branch false t152145 [(2,t152146),(6,t152147),(8,t152148)])
theorem t112437_ok : checkTreeNode 12 85 11 [3,1,0,9,5,10,0,7,0,6,2] [] [] t112437 = true := by
  dsimp only [t112437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152145_ok,t152146_ok,t152147_ok,t152148_ok]
  decide +kernel
def t112436 : CertTree := (.conflictDup 0 3 3 5)
theorem t112436_ok : checkTreeNode 12 85 11 [3,1,10,9,5,0,0,7,0,6,2] [] [] t112436 = true := by
  decide +kernel
def t112435 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t112435_ok : checkTreeNode 12 85 11 [3,1,0,9,5,0,0,7,0,6,2] [10] [] t112435 = true := by
  decide +kernel
def t73876 : CertTree := (.advance 9 11 t112516)
theorem t73876_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,7,0,9,8,2] [] [] t73876 = true := by
  dsimp only [t73876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112516_ok]
  decide +kernel
def t73875 : CertTree := (.advance 9 11 t112515)
theorem t73875_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,7,9,0,8,2] [] [] t73875 = true := by
  dsimp only [t73875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112515_ok]
  decide +kernel
def t73874 : CertTree := (.advance 9 11 t112514)
theorem t73874_ok : checkTreeNode 12 85 10 [3,1,0,6,9,5,7,0,0,8,2] [] [] t73874 = true := by
  dsimp only [t73874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112514_ok]
  decide +kernel
def t73873 : CertTree := (.conflictDup 1 3 9 11)
theorem t73873_ok : checkTreeNode 12 85 10 [3,1,9,6,0,5,7,0,0,8,2] [] [] t73873 = true := by
  decide +kernel
def t73872 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t73872_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,7,0,0,8,2] [9] [] t73872 = true := by
  decide +kernel
def t73871 : CertTree := (.branch false t112510 [(2,t112511),(4,t112512),(7,t112513)])
theorem t73871_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,7,0,8,9,2] [] [] t73871 = true := by
  dsimp only [t73871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112510_ok,t112511_ok,t112512_ok,t112513_ok]
  decide +kernel
def t73870 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t73870_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,7,9,8,0,2] [] [] t73870 = true := by
  decide +kernel
def t73869 : CertTree := (.branch false t112506 [(2,t112507),(7,t112508),(9,t112509)])
theorem t73869_ok : checkTreeNode 12 85 10 [3,1,0,6,9,5,7,0,8,0,2] [] [] t73869 = true := by
  dsimp only [t73869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112506_ok,t112507_ok,t112508_ok,t112509_ok]
  decide +kernel
def t73868 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(1666,p 0x16a508420294a)] [])
theorem t73868_ok : checkTreeNode 12 85 10 [3,1,9,6,0,5,7,0,8,0,2] [] [] t73868 = true := by
  decide +kernel
def t73867 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t73867_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,7,0,8,0,2] [9] [] t73867 = true := by
  decide +kernel
def t73866 : CertTree := (.branch false t112502 [(2,t112503),(4,t112504),(8,t112505)])
theorem t73866_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,7,8,0,9,2] [] [] t73866 = true := by
  dsimp only [t73866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112502_ok,t112503_ok,t112504_ok,t112505_ok]
  decide +kernel
def t73865 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t73865_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,7,8,9,0,2] [] [] t73865 = true := by
  decide +kernel
def t73864 : CertTree := (.conflictDup 3 5 6 8)
theorem t73864_ok : checkTreeNode 12 85 10 [3,1,0,6,9,5,7,8,0,0,2] [] [] t73864 = true := by
  decide +kernel
def t73863 : CertTree := (.conflictDup 2 4 6 8)
theorem t73863_ok : checkTreeNode 12 85 10 [3,1,9,6,0,5,7,8,0,0,2] [] [] t73863 = true := by
  decide +kernel
def t73862 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t73862_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,7,8,0,0,2] [9] [] t73862 = true := by
  decide +kernel
def t73861 : CertTree := (.branch false t112498 [(2,t112499),(7,t112500),(8,t112501)])
theorem t73861_ok : checkTreeNode 12 85 10 [3,1,0,6,8,5,7,0,0,9,2] [] [] t73861 = true := by
  dsimp only [t73861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112498_ok,t112499_ok,t112500_ok,t112501_ok]
  decide +kernel
def t73860 : CertTree := (.dual 15 [(1,p 0xb96a4972d0716830941442083c718838c2)] [])
theorem t73860_ok : checkTreeNode 12 85 10 [3,1,0,6,8,5,7,0,9,0,2] [] [] t73860 = true := by
  decide +kernel
def t73859 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c4a4c34518828c2)] [])
theorem t73859_ok : checkTreeNode 12 85 10 [3,1,0,6,8,5,7,9,0,0,2] [] [] t73859 = true := by
  decide +kernel
def t73858 : CertTree := (.conflictDup 0 3 4 6)
theorem t73858_ok : checkTreeNode 12 85 10 [3,1,9,6,8,5,7,0,0,0,2] [] [] t73858 = true := by
  decide +kernel
def t73857 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t73857_ok : checkTreeNode 12 85 10 [3,1,0,6,8,5,7,0,0,0,2] [9] [] t73857 = true := by
  decide +kernel
def t73856 : CertTree := (.advance 9 11 t112497)
theorem t73856_ok : checkTreeNode 12 85 10 [3,1,0,6,7,5,0,0,9,8,2] [] [] t73856 = true := by
  dsimp only [t73856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112497_ok]
  decide +kernel
def t73855 : CertTree := (.advance 9 11 t112496)
theorem t73855_ok : checkTreeNode 12 85 10 [3,1,0,6,7,5,0,9,0,8,2] [] [] t73855 = true := by
  dsimp only [t73855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112496_ok]
  decide +kernel
def t73854 : CertTree := (.advance 9 11 t112495)
theorem t73854_ok : checkTreeNode 12 85 10 [3,1,0,6,7,5,9,0,0,8,2] [] [] t73854 = true := by
  dsimp only [t73854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112495_ok]
  decide +kernel
def t73853 : CertTree := (.conflictDup 1 3 9 11)
theorem t73853_ok : checkTreeNode 12 85 10 [3,1,9,6,7,5,0,0,0,8,2] [] [] t73853 = true := by
  decide +kernel
def t73852 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t73852_ok : checkTreeNode 12 85 10 [3,1,0,6,7,5,0,0,0,8,2] [9] [] t73852 = true := by
  decide +kernel
def t73851 : CertTree := (.branch false t112491 [(2,t112492),(6,t112493),(7,t112494)])
theorem t73851_ok : checkTreeNode 12 85 10 [3,1,0,6,7,5,0,0,8,9,2] [] [] t73851 = true := by
  dsimp only [t73851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112491_ok,t112492_ok,t112493_ok,t112494_ok]
  decide +kernel
def t73850 : CertTree := (.branch false t112487 [(2,t112488),(6,t112489),(9,t112490)])
theorem t73850_ok : checkTreeNode 12 85 10 [3,1,0,6,7,5,0,9,8,0,2] [] [] t73850 = true := by
  dsimp only [t73850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112487_ok,t112488_ok,t112489_ok,t112490_ok]
  decide +kernel
def t73849 : CertTree := (.branch false t112483 [(2,t112484),(7,t112485),(9,t112486)])
theorem t73849_ok : checkTreeNode 12 85 10 [3,1,0,6,7,5,9,0,8,0,2] [] [] t73849 = true := by
  dsimp only [t73849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112483_ok,t112484_ok,t112485_ok,t112486_ok]
  decide +kernel
def t73848 : CertTree := (.conflictDup 0 3 3 5)
theorem t73848_ok : checkTreeNode 12 85 10 [3,1,9,6,7,5,0,0,8,0,2] [] [] t73848 = true := by
  decide +kernel
def t73847 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t73847_ok : checkTreeNode 12 85 10 [3,1,0,6,7,5,0,0,8,0,2] [9] [] t73847 = true := by
  decide +kernel
def t73846 : CertTree := (.branch false t112479 [(2,t112480),(6,t112481),(8,t112482)])
theorem t73846_ok : checkTreeNode 12 85 10 [3,1,0,6,7,5,0,8,0,9,2] [] [] t73846 = true := by
  dsimp only [t73846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112479_ok,t112480_ok,t112481_ok,t112482_ok]
  decide +kernel
def t73845 : CertTree := (.branch false t112475 [(2,t112476),(6,t112477),(9,t112478)])
theorem t73845_ok : checkTreeNode 12 85 10 [3,1,0,6,7,5,0,8,9,0,2] [] [] t73845 = true := by
  dsimp only [t73845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112475_ok,t112476_ok,t112477_ok,t112478_ok]
  decide +kernel
def t73844 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c4a4c34518828c2)] [])
theorem t73844_ok : checkTreeNode 12 85 10 [3,1,0,6,7,5,9,8,0,0,2] [] [] t73844 = true := by
  decide +kernel
def t73843 : CertTree := (.conflictDup 0 3 3 5)
theorem t73843_ok : checkTreeNode 12 85 10 [3,1,9,6,7,5,0,8,0,0,2] [] [] t73843 = true := by
  decide +kernel
def t73842 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t73842_ok : checkTreeNode 12 85 10 [3,1,0,6,7,5,0,8,0,0,2] [9] [] t73842 = true := by
  decide +kernel
def t73841 : CertTree := (.branch false t112470 [(2,t112471),(3,t112472),(5,t112473),(6,t112474)])
theorem t73841_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,0,9,7,6,2] [] [] t73841 = true := by
  dsimp only [t73841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112470_ok,t112471_ok,t112472_ok,t112473_ok,t112474_ok]
  decide +kernel
def t73840 : CertTree := (.branch false t112465 [(2,t112466),(3,t112467),(5,t112468),(7,t112469)])
theorem t73840_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,9,0,7,6,2] [] [] t73840 = true := by
  dsimp only [t73840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112465_ok,t112466_ok,t112467_ok,t112468_ok,t112469_ok]
  decide +kernel
def t73839 : CertTree := (.branch false t112460 [(2,t112461),(3,t112462),(6,t112463),(7,t112464)])
theorem t73839_ok : checkTreeNode 12 85 10 [3,1,0,0,5,9,0,0,7,6,2] [] [] t73839 = true := by
  dsimp only [t73839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112460_ok,t112461_ok,t112462_ok,t112463_ok,t112464_ok]
  decide +kernel
def t73838 : CertTree := (.branch false t112455 [(2,t112456),(5,t112457),(6,t112458),(7,t112459)])
theorem t73838_ok : checkTreeNode 12 85 10 [3,1,0,9,5,0,0,0,7,6,2] [] [] t73838 = true := by
  dsimp only [t73838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112455_ok,t112456_ok,t112457_ok,t112458_ok,t112459_ok]
  decide +kernel
def t73837 : CertTree := (.conflictDup 0 3 8 10)
theorem t73837_ok : checkTreeNode 12 85 10 [3,1,9,0,5,0,0,0,7,6,2] [] [] t73837 = true := by
  decide +kernel
def t73836 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t73836_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,0,0,7,6,2] [9] [] t73836 = true := by
  decide +kernel
def t73835 : CertTree := (.branch false t112450 [(2,t112451),(3,t112452),(5,t112453),(6,t112454)])
theorem t73835_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,0,7,9,6,2] [] [] t73835 = true := by
  dsimp only [t73835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112450_ok,t112451_ok,t112452_ok,t112453_ok,t112454_ok]
  decide +kernel
def t73834 : CertTree := (.branch false t112445 [(2,t112446),(3,t112447),(5,t112448),(8,t112449)])
theorem t73834_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,9,7,0,6,2] [] [] t73834 = true := by
  dsimp only [t73834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112445_ok,t112446_ok,t112447_ok,t112448_ok,t112449_ok]
  decide +kernel
def t73833 : CertTree := (.branch false t112440 [(2,t112441),(3,t112442),(6,t112443),(8,t112444)])
theorem t73833_ok : checkTreeNode 12 85 10 [3,1,0,0,5,9,0,7,0,6,2] [] [] t73833 = true := by
  dsimp only [t73833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112440_ok,t112441_ok,t112442_ok,t112443_ok,t112444_ok]
  decide +kernel
def t73832 : CertTree := (.branch false t112435 [(2,t112436),(5,t112437),(6,t112438),(8,t112439)])
theorem t73832_ok : checkTreeNode 12 85 10 [3,1,0,9,5,0,0,7,0,6,2] [] [] t73832 = true := by
  dsimp only [t73832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112435_ok,t112436_ok,t112437_ok,t112438_ok,t112439_ok]
  decide +kernel
def t73831 : CertTree := (.dual 1 [(1,p 0x4a523c63182108)] [])
theorem t73831_ok : checkTreeNode 12 85 10 [3,1,9,0,5,0,0,7,0,6,2] [] [] t73831 = true := by
  decide +kernel
def t73830 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t73830_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,0,7,0,6,2] [9] [] t73830 = true := by
  decide +kernel
def t39812 : CertTree := (.branch false t73872 [(2,t73873),(4,t73874),(7,t73875),(8,t73876)])
theorem t39812_ok : checkTreeNode 12 85 9 [3,1,0,6,0,5,7,0,0,8,2] [] [] t39812 = true := by
  dsimp only [t39812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73872_ok,t73873_ok,t73874_ok,t73875_ok,t73876_ok]
  decide +kernel
def t39811 : CertTree := (.branch false t73867 [(2,t73868),(4,t73869),(7,t73870),(9,t73871)])
theorem t39811_ok : checkTreeNode 12 85 9 [3,1,0,6,0,5,7,0,8,0,2] [] [] t39811 = true := by
  dsimp only [t39811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73867_ok,t73868_ok,t73869_ok,t73870_ok,t73871_ok]
  decide +kernel
def t39810 : CertTree := (.branch false t73862 [(2,t73863),(4,t73864),(8,t73865),(9,t73866)])
theorem t39810_ok : checkTreeNode 12 85 9 [3,1,0,6,0,5,7,8,0,0,2] [] [] t39810 = true := by
  dsimp only [t39810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73862_ok,t73863_ok,t73864_ok,t73865_ok,t73866_ok]
  decide +kernel
def t39809 : CertTree := (.branch false t73857 [(2,t73858),(7,t73859),(8,t73860),(9,t73861)])
theorem t39809_ok : checkTreeNode 12 85 9 [3,1,0,6,8,5,7,0,0,0,2] [] [] t39809 = true := by
  dsimp only [t39809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73857_ok,t73858_ok,t73859_ok,t73860_ok,t73861_ok]
  decide +kernel
def t39808 : CertTree := (.conflictDup 0 3 5 7)
theorem t39808_ok : checkTreeNode 12 85 9 [3,1,8,6,0,5,7,0,0,0,2] [] [] t39808 = true := by
  decide +kernel
def t39807 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t39807_ok : checkTreeNode 12 85 9 [3,1,0,6,0,5,7,0,0,0,2] [8] [] t39807 = true := by
  decide +kernel
def t39806 : CertTree := (.branch false t73852 [(2,t73853),(6,t73854),(7,t73855),(8,t73856)])
theorem t39806_ok : checkTreeNode 12 85 9 [3,1,0,6,7,5,0,0,0,8,2] [] [] t39806 = true := by
  dsimp only [t39806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73852_ok,t73853_ok,t73854_ok,t73855_ok,t73856_ok]
  decide +kernel
def t39805 : CertTree := (.branch false t73847 [(2,t73848),(6,t73849),(7,t73850),(9,t73851)])
theorem t39805_ok : checkTreeNode 12 85 9 [3,1,0,6,7,5,0,0,8,0,2] [] [] t39805 = true := by
  dsimp only [t39805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73847_ok,t73848_ok,t73849_ok,t73850_ok,t73851_ok]
  decide +kernel
def t39804 : CertTree := (.branch false t73842 [(2,t73843),(6,t73844),(8,t73845),(9,t73846)])
theorem t39804_ok : checkTreeNode 12 85 9 [3,1,0,6,7,5,0,8,0,0,2] [] [] t39804 = true := by
  dsimp only [t39804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73842_ok,t73843_ok,t73844_ok,t73845_ok,t73846_ok]
  decide +kernel
def t39803 : CertTree := (.conflictDup 3 5 5 7)
theorem t39803_ok : checkTreeNode 12 85 9 [3,1,0,6,7,5,8,0,0,0,2] [] [] t39803 = true := by
  decide +kernel
def t39802 : CertTree := (.conflictDup 0 3 4 6)
theorem t39802_ok : checkTreeNode 12 85 9 [3,1,8,6,7,5,0,0,0,0,2] [] [] t39802 = true := by
  decide +kernel
def t39801 : CertTree := (.dual 48 [(2,p 0x2ebaeb92730839439c834518828c2),(1,p 0x175d74c839839ca2c418820c2),(2,p 0x175d744839839ca24418820c2),(3,p 0xbae8a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t39801_ok : checkTreeNode 12 85 9 [3,1,0,6,7,5,0,0,0,0,2] [8] [] t39801 = true := by
  decide +kernel
def t39800 : CertTree := (.branch false t73836 [(2,t73837),(3,t73838),(5,t73839),(6,t73840),(7,t73841)])
theorem t39800_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,0,0,7,6,2] [] [] t39800 = true := by
  dsimp only [t39800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73836_ok,t73837_ok,t73838_ok,t73839_ok,t73840_ok,t73841_ok]
  decide +kernel
def t39799 : CertTree := (.branch false t73830 [(2,t73831),(3,t73832),(5,t73833),(6,t73834),(8,t73835)])
theorem t39799_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,0,7,0,6,2] [] [] t39799 = true := by
  dsimp only [t39799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73830_ok,t73831_ok,t73832_ok,t73833_ok,t73834_ok,t73835_ok]
  decide +kernel
def t19696 : CertTree := (.branch false t39807 [(2,t39808),(4,t39809),(7,t39810),(8,t39811),(9,t39812)])
theorem t19696_ok : checkTreeNode 12 85 8 [3,1,0,6,0,5,7,0,0,0,2] [] [] t19696 = true := by
  dsimp only [t19696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39807_ok,t39808_ok,t39809_ok,t39810_ok,t39811_ok,t39812_ok]
  decide +kernel
def t19695 : CertTree := (.branch false t39801 [(2,t39802),(6,t39803),(7,t39804),(8,t39805),(9,t39806)])
theorem t19695_ok : checkTreeNode 12 85 8 [3,1,0,6,7,5,0,0,0,0,2] [] [] t19695 = true := by
  dsimp only [t19695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39801_ok,t39802_ok,t39803_ok,t39804_ok,t39805_ok,t39806_ok]
  decide +kernel
def t19694 : CertTree := (.dual 10001 [(1667,p 0xbae9a241cc3462902946),(833,p 0x175d3448398314a)] [])
theorem t19694_ok : checkTreeNode 12 85 8 [3,1,7,6,0,5,0,0,0,0,2] [] [] t19694 = true := by
  decide +kernel
def t19693 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t19693_ok : checkTreeNode 12 85 8 [3,1,0,6,0,5,0,0,0,0,2] [7] [] t19693 = true := by
  decide +kernel
def t19692 : CertTree := (.advance 9 11 t39800)
theorem t19692_ok : checkTreeNode 12 85 8 [3,1,0,0,5,0,0,0,7,6,2] [] [] t19692 = true := by
  dsimp only [t19692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39800_ok]
  decide +kernel
def t19691 : CertTree := (.advance 9 11 t39799)
theorem t19691_ok : checkTreeNode 12 85 8 [3,1,0,0,5,0,0,7,0,6,2] [] [] t19691 = true := by
  dsimp only [t19691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39799_ok]
  decide +kernel
end Pure12L85
