import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211158 : CertTree := (.conflictDup 1 6 6 11)
theorem t211158_ok : checkTreeNode 12 85 19 [1,3,18,8,5,7,14,10,6,9,2] [] [] t211158 = true := by
  decide +kernel
def t211157 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211157_ok : checkTreeNode 12 85 19 [1,3,0,8,5,7,14,10,6,9,2] [18] [] t211157 = true := by
  decide +kernel
def t210987 : CertTree := (.branch false t211157 [(2,t211158)])
theorem t210987_ok : checkTreeNode 12 85 18 [1,3,0,8,5,7,14,10,6,9,2] [] [] t210987 = true := by
  dsimp only [t210987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211157_ok,t211158_ok]
  decide +kernel
def t210451 : CertTree := (.advance 8 11 t210987)
theorem t210451_ok : checkTreeNode 12 85 17 [1,3,0,8,5,7,14,10,6,9,2] [] [] t210451 = true := by
  dsimp only [t210451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210987_ok]
  decide +kernel
def t210450 : CertTree := (.conflictDup 3 5 8 11)
theorem t210450_ok : checkTreeNode 12 85 17 [1,3,7,16,5,9,8,12,6,13,2] [] [] t210450 = true := by
  decide +kernel
def t210449 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210449_ok : checkTreeNode 12 85 17 [1,3,7,0,5,9,8,12,6,13,2] [16] [] t210449 = true := by
  decide +kernel
def t210448 : CertTree := (.conflictDup 3 5 7 9)
theorem t210448_ok : checkTreeNode 12 85 17 [1,3,7,16,5,8,9,15,6,12,2] [] [] t210448 = true := by
  decide +kernel
def t210447 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210447_ok : checkTreeNode 12 85 17 [1,3,7,0,5,8,9,15,6,12,2] [16] [] t210447 = true := by
  decide +kernel
def t208947 : CertTree := (.advance 7 9 t210451)
theorem t208947_ok : checkTreeNode 12 85 16 [1,3,0,8,5,7,14,10,6,9,2] [] [] t208947 = true := by
  dsimp only [t208947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210451_ok]
  decide +kernel
def t208946 : CertTree := (.branch false t210449 [(3,t210450)])
theorem t208946_ok : checkTreeNode 12 85 16 [1,3,7,0,5,9,8,12,6,13,2] [] [] t208946 = true := by
  dsimp only [t208946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210449_ok,t210450_ok]
  decide +kernel
def t208945 : CertTree := (.branch false t210447 [(3,t210448)])
theorem t208945_ok : checkTreeNode 12 85 16 [1,3,7,0,5,8,9,15,6,12,2] [] [] t208945 = true := by
  dsimp only [t208945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210447_ok,t210448_ok]
  decide +kernel
def t208944 : CertTree := (.conflictDup 3 5 8 11)
theorem t208944_ok : checkTreeNode 12 85 16 [1,3,7,15,5,8,9,0,6,12,2] [] [] t208944 = true := by
  decide +kernel
def t208943 : CertTree := (.dual 48 [(2,p 0x172d0712830841478c41852082902),(1,p 0xb92838841868a41842082102),(2,p 0xb90838841868841842082102),(3,p 0x44841c2908),(1,p 0x84202108)] [])
theorem t208943_ok : checkTreeNode 12 85 16 [1,3,7,0,5,8,9,0,6,12,2] [15] [] t208943 = true := by
  decide +kernel
def t208942 : CertTree := (.conflictDup 2 4 8 10)
theorem t208942_ok : checkTreeNode 12 85 16 [1,3,8,14,5,13,10,6,15,7,2] [] [] t208942 = true := by
  decide +kernel
def t208941 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208941_ok : checkTreeNode 12 85 16 [1,3,8,14,5,13,10,6,0,7,2] [15] [] t208941 = true := by
  decide +kernel
def t204161 : CertTree := (.advance 8 10 t208947)
theorem t204161_ok : checkTreeNode 12 85 15 [1,3,0,8,5,7,14,10,6,9,2] [] [] t204161 = true := by
  dsimp only [t204161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208947_ok]
  decide +kernel
def t204160 : CertTree := (.conflictDup 1 3 8 11)
theorem t204160_ok : checkTreeNode 12 85 15 [1,3,14,8,5,7,0,10,6,9,2] [] [] t204160 = true := by
  decide +kernel
def t204159 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t204159_ok : checkTreeNode 12 85 15 [1,3,0,8,5,7,0,10,6,9,2] [14] [] t204159 = true := by
  decide +kernel
def t204158 : CertTree := (.conflictDup 4 7 7 11)
theorem t204158_ok : checkTreeNode 12 85 15 [1,3,0,7,5,8,14,10,6,9,2] [] [] t204158 = true := by
  decide +kernel
def t204157 : CertTree := (.conflictDup 1 3 8 11)
theorem t204157_ok : checkTreeNode 12 85 15 [1,3,14,7,5,8,0,10,6,9,2] [] [] t204157 = true := by
  decide +kernel
def t204156 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t204156_ok : checkTreeNode 12 85 15 [1,3,0,7,5,8,0,10,6,9,2] [14] [] t204156 = true := by
  decide +kernel
def t204155 : CertTree := (.conflictDup 3 6 7 9)
theorem t204155_ok : checkTreeNode 12 85 15 [1,3,0,7,5,8,10,14,6,9,2] [] [] t204155 = true := by
  decide +kernel
def t204154 : CertTree := (.conflictDup 1 3 8 11)
theorem t204154_ok : checkTreeNode 12 85 15 [1,3,14,7,5,8,10,0,6,9,2] [] [] t204154 = true := by
  decide +kernel
def t204153 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204153_ok : checkTreeNode 12 85 15 [1,3,0,7,5,8,10,0,6,9,2] [14] [] t204153 = true := by
  decide +kernel
def t204152 : CertTree := (.advance 9 11 t208946)
theorem t204152_ok : checkTreeNode 12 85 15 [1,3,7,0,5,9,8,12,6,13,2] [] [] t204152 = true := by
  dsimp only [t204152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208946_ok]
  decide +kernel
def t204151 : CertTree := (.conflictDup 5 7 8 10)
theorem t204151_ok : checkTreeNode 12 85 15 [1,3,7,0,5,8,12,9,6,14,2] [] [] t204151 = true := by
  decide +kernel
def t204150 : CertTree := (.conflictDup 3 6 6 9)
theorem t204150_ok : checkTreeNode 12 85 15 [1,3,7,14,5,8,12,9,6,0,2] [] [] t204150 = true := by
  decide +kernel
def t204149 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204149_ok : checkTreeNode 12 85 15 [1,3,7,0,5,8,12,9,6,0,2] [14] [] t204149 = true := by
  decide +kernel
def t204148 : CertTree := (.branch false t208943 [(3,t208944),(7,t208945)])
theorem t204148_ok : checkTreeNode 12 85 15 [1,3,7,0,5,8,9,0,6,12,2] [] [] t204148 = true := by
  dsimp only [t204148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208943_ok,t208944_ok,t208945_ok]
  decide +kernel
def t204147 : CertTree := (.conflictDup 4 7 8 11)
theorem t204147_ok : checkTreeNode 12 85 15 [1,3,7,0,5,8,9,12,6,14,2] [] [] t204147 = true := by
  decide +kernel
def t204146 : CertTree := (.conflictDup 3 6 6 9)
theorem t204146_ok : checkTreeNode 12 85 15 [1,3,7,14,5,8,9,12,6,0,2] [] [] t204146 = true := by
  decide +kernel
def t204145 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204145_ok : checkTreeNode 12 85 15 [1,3,7,0,5,8,9,12,6,0,2] [14] [] t204145 = true := by
  decide +kernel
def t204144 : CertTree := (.conflictDup 4 6 7 9)
theorem t204144_ok : checkTreeNode 12 85 15 [1,3,8,0,5,14,10,6,13,7,2] [] [] t204144 = true := by
  decide +kernel
def t204143 : CertTree := (.conflictDup 2 4 8 11)
theorem t204143_ok : checkTreeNode 12 85 15 [1,3,8,14,5,0,10,6,13,7,2] [] [] t204143 = true := by
  decide +kernel
def t204142 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t204142_ok : checkTreeNode 12 85 15 [1,3,8,0,5,0,10,6,13,7,2] [14] [] t204142 = true := by
  decide +kernel
def t204141 : CertTree := (.conflictDup 5 7 8 11)
theorem t204141_ok : checkTreeNode 12 85 15 [1,3,8,0,5,13,10,6,14,7,2] [] [] t204141 = true := by
  decide +kernel
def t204140 : CertTree := (.branch false t208941 [(8,t208942)])
theorem t204140_ok : checkTreeNode 12 85 15 [1,3,8,14,5,13,10,6,0,7,2] [] [] t204140 = true := by
  dsimp only [t204140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208941_ok,t208942_ok]
  decide +kernel
def t204139 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204139_ok : checkTreeNode 12 85 15 [1,3,8,0,5,13,10,6,0,7,2] [14] [] t204139 = true := by
  decide +kernel
def t204138 : CertTree := (.conflictDup 2 4 8 10)
theorem t204138_ok : checkTreeNode 12 85 15 [1,3,8,13,5,0,10,6,14,7,2] [] [] t204138 = true := by
  decide +kernel
def t204137 : CertTree := (.conflictDup 0 5 5 8)
theorem t204137_ok : checkTreeNode 12 85 15 [1,3,8,13,5,14,10,6,0,7,2] [] [] t204137 = true := by
  decide +kernel
def t204136 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t204136_ok : checkTreeNode 12 85 15 [1,3,8,13,5,0,10,6,0,7,2] [14] [] t204136 = true := by
  decide +kernel
def t192636 : CertTree := (.branch false t204159 [(2,t204160),(6,t204161)])
theorem t192636_ok : checkTreeNode 12 85 14 [1,3,0,8,5,7,0,10,6,9,2] [] [] t192636 = true := by
  dsimp only [t192636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204159_ok,t204160_ok,t204161_ok]
  decide +kernel
def t192635 : CertTree := (.conflictDup 3 6 7 11)
theorem t192635_ok : checkTreeNode 12 85 14 [1,3,0,7,5,13,11,9,6,8,2] [] [] t192635 = true := by
  decide +kernel
def t192634 : CertTree := (.conflictDup 1 3 8 11)
theorem t192634_ok : checkTreeNode 12 85 14 [1,3,13,7,5,0,11,9,6,8,2] [] [] t192634 = true := by
  decide +kernel
def t192633 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192633_ok : checkTreeNode 12 85 14 [1,3,0,7,5,0,11,9,6,8,2] [13] [] t192633 = true := by
  decide +kernel
def t192632 : CertTree := (.conflictDup 4 7 7 11)
theorem t192632_ok : checkTreeNode 12 85 14 [1,3,0,7,5,13,9,11,6,8,2] [] [] t192632 = true := by
  decide +kernel
def t192631 : CertTree := (.conflictDup 1 3 8 11)
theorem t192631_ok : checkTreeNode 12 85 14 [1,3,13,7,5,0,9,11,6,8,2] [] [] t192631 = true := by
  decide +kernel
def t192630 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192630_ok : checkTreeNode 12 85 14 [1,3,0,7,5,0,9,11,6,8,2] [13] [] t192630 = true := by
  decide +kernel
def t192629 : CertTree := (.conflictDup 3 6 7 11)
theorem t192629_ok : checkTreeNode 12 85 14 [1,3,0,7,5,13,10,8,6,9,2] [] [] t192629 = true := by
  decide +kernel
def t192628 : CertTree := (.conflictDup 0 3 8 11)
theorem t192628_ok : checkTreeNode 12 85 14 [1,3,13,7,5,0,10,8,6,9,2] [] [] t192628 = true := by
  decide +kernel
def t192627 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192627_ok : checkTreeNode 12 85 14 [1,3,0,7,5,0,10,8,6,9,2] [13] [] t192627 = true := by
  decide +kernel
def t192626 : CertTree := (.conflictDup 3 6 7 10)
theorem t192626_ok : checkTreeNode 12 85 14 [1,3,0,7,5,13,8,10,6,9,2] [] [] t192626 = true := by
  decide +kernel
def t192625 : CertTree := (.conflictDup 0 3 8 11)
theorem t192625_ok : checkTreeNode 12 85 14 [1,3,13,7,5,0,8,10,6,9,2] [] [] t192625 = true := by
  decide +kernel
def t192624 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192624_ok : checkTreeNode 12 85 14 [1,3,0,7,5,0,8,10,6,9,2] [13] [] t192624 = true := by
  decide +kernel
def t192623 : CertTree := (.branch false t204156 [(2,t204157),(6,t204158)])
theorem t192623_ok : checkTreeNode 12 85 14 [1,3,0,7,5,8,0,10,6,9,2] [] [] t192623 = true := by
  dsimp only [t192623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204156_ok,t204157_ok,t204158_ok]
  decide +kernel
def t192622 : CertTree := (.branch false t204153 [(2,t204154),(7,t204155)])
theorem t192622_ok : checkTreeNode 12 85 14 [1,3,0,7,5,8,10,0,6,9,2] [] [] t192622 = true := by
  dsimp only [t192622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204153_ok,t204154_ok,t204155_ok]
  decide +kernel
def t192621 : CertTree := (.conflictDup 4 6 8 10)
theorem t192621_ok : checkTreeNode 12 85 14 [1,3,7,0,5,13,8,9,6,12,2] [] [] t192621 = true := by
  decide +kernel
def t192620 : CertTree := (.conflictDup 2 4 8 11)
theorem t192620_ok : checkTreeNode 12 85 14 [1,3,7,13,5,0,8,9,6,12,2] [] [] t192620 = true := by
  decide +kernel
def t192619 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t192619_ok : checkTreeNode 12 85 14 [1,3,7,0,5,0,8,9,6,12,2] [13] [] t192619 = true := by
  decide +kernel
def t192618 : CertTree := (.advance 4 6 t204152)
theorem t192618_ok : checkTreeNode 12 85 14 [1,3,7,0,5,9,8,12,6,13,2] [] [] t192618 = true := by
  dsimp only [t192618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204152_ok]
  decide +kernel
def t192617 : CertTree := (.conflictDup 3 5 7 9)
theorem t192617_ok : checkTreeNode 12 85 14 [1,3,7,13,5,9,8,12,6,0,2] [] [] t192617 = true := by
  decide +kernel
def t192616 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t192616_ok : checkTreeNode 12 85 14 [1,3,7,0,5,9,8,12,6,0,2] [13] [] t192616 = true := by
  decide +kernel
def t192615 : CertTree := (.branch false t204149 [(3,t204150),(9,t204151)])
theorem t192615_ok : checkTreeNode 12 85 14 [1,3,7,0,5,8,12,9,6,0,2] [] [] t192615 = true := by
  dsimp only [t192615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204149_ok,t204150_ok,t204151_ok]
  decide +kernel
def t192614 : CertTree := (.advance 9 11 t204148)
theorem t192614_ok : checkTreeNode 12 85 14 [1,3,7,0,5,8,9,0,6,12,2] [] [] t192614 = true := by
  dsimp only [t192614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204148_ok]
  decide +kernel
def t192613 : CertTree := (.branch false t204145 [(3,t204146),(9,t204147)])
theorem t192613_ok : checkTreeNode 12 85 14 [1,3,7,0,5,8,9,12,6,0,2] [] [] t192613 = true := by
  dsimp only [t192613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204145_ok,t204146_ok,t204147_ok]
  decide +kernel
def t192612 : CertTree := (.branch false t204142 [(3,t204143),(5,t204144)])
theorem t192612_ok : checkTreeNode 12 85 14 [1,3,8,0,5,0,10,6,13,7,2] [] [] t192612 = true := by
  dsimp only [t192612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204142_ok,t204143_ok,t204144_ok]
  decide +kernel
def t192611 : CertTree := (.branch false t204139 [(3,t204140),(8,t204141)])
theorem t192611_ok : checkTreeNode 12 85 14 [1,3,8,0,5,13,10,6,0,7,2] [] [] t192611 = true := by
  dsimp only [t192611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204139_ok,t204140_ok,t204141_ok]
  decide +kernel
def t192610 : CertTree := (.branch false t204136 [(5,t204137),(8,t204138)])
theorem t192610_ok : checkTreeNode 12 85 14 [1,3,8,13,5,0,10,6,0,7,2] [] [] t192610 = true := by
  dsimp only [t192610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204136_ok,t204137_ok,t204138_ok]
  decide +kernel
def t192609 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t192609_ok : checkTreeNode 12 85 14 [1,3,8,0,5,0,10,6,0,7,2] [13] [] t192609 = true := by
  decide +kernel
def t169156 : CertTree := (.advance 3 5 t192636)
theorem t169156_ok : checkTreeNode 12 85 13 [1,3,0,8,5,7,0,10,6,9,2] [] [] t169156 = true := by
  dsimp only [t169156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192636_ok]
  decide +kernel
def t169155 : CertTree := (.branch false t192633 [(2,t192634),(5,t192635)])
theorem t169155_ok : checkTreeNode 12 85 13 [1,3,0,7,5,0,11,9,6,8,2] [] [] t169155 = true := by
  dsimp only [t169155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192633_ok,t192634_ok,t192635_ok]
  decide +kernel
def t169154 : CertTree := (.branch false t192630 [(2,t192631),(5,t192632)])
theorem t169154_ok : checkTreeNode 12 85 13 [1,3,0,7,5,0,9,11,6,8,2] [] [] t169154 = true := by
  dsimp only [t169154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192630_ok,t192631_ok,t192632_ok]
  decide +kernel
def t169153 : CertTree := (.branch false t192627 [(2,t192628),(5,t192629)])
theorem t169153_ok : checkTreeNode 12 85 13 [1,3,0,7,5,0,10,8,6,9,2] [] [] t169153 = true := by
  dsimp only [t169153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192627_ok,t192628_ok,t192629_ok]
  decide +kernel
def t169152 : CertTree := (.branch false t192624 [(2,t192625),(5,t192626)])
theorem t169152_ok : checkTreeNode 12 85 13 [1,3,0,7,5,0,8,10,6,9,2] [] [] t169152 = true := by
  dsimp only [t169152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192624_ok,t192625_ok,t192626_ok]
  decide +kernel
def t169151 : CertTree := (.advance 4 6 t192623)
theorem t169151_ok : checkTreeNode 12 85 13 [1,3,0,7,5,8,0,10,6,9,2] [] [] t169151 = true := by
  dsimp only [t169151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192623_ok]
  decide +kernel
def t169150 : CertTree := (.advance 4 6 t192622)
theorem t169150_ok : checkTreeNode 12 85 13 [1,3,0,7,5,8,10,0,6,9,2] [] [] t169150 = true := by
  dsimp only [t169150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192622_ok]
  decide +kernel
def t169149 : CertTree := (.conflictDup 7 9 9 11)
theorem t169149_ok : checkTreeNode 12 85 13 [1,3,7,0,5,0,9,8,6,12,2] [] [] t169149 = true := by
  decide +kernel
def t169148 : CertTree := (.conflictDup 4 6 6 8)
theorem t169148_ok : checkTreeNode 12 85 13 [1,3,7,0,5,12,9,8,6,0,2] [] [] t169148 = true := by
  decide +kernel
def t169147 : CertTree := (.conflictDup 0 4 6 9)
theorem t169147_ok : checkTreeNode 12 85 13 [1,3,7,12,5,0,9,8,6,0,2] [] [] t169147 = true := by
  decide +kernel
def t169146 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t169146_ok : checkTreeNode 12 85 13 [1,3,7,0,5,0,9,8,6,0,2] [12] [] t169146 = true := by
  decide +kernel
def t169145 : CertTree := (.branch false t192619 [(3,t192620),(5,t192621)])
theorem t169145_ok : checkTreeNode 12 85 13 [1,3,7,0,5,0,8,9,6,12,2] [] [] t169145 = true := by
  dsimp only [t169145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192619_ok,t192620_ok,t192621_ok]
  decide +kernel
def t169144 : CertTree := (.conflictDup 4 6 6 8)
theorem t169144_ok : checkTreeNode 12 85 13 [1,3,7,0,5,12,8,9,6,0,2] [] [] t169144 = true := by
  decide +kernel
def t169143 : CertTree := (.conflictDup 0 4 6 9)
theorem t169143_ok : checkTreeNode 12 85 13 [1,3,7,12,5,0,8,9,6,0,2] [] [] t169143 = true := by
  decide +kernel
def t169142 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t169142_ok : checkTreeNode 12 85 13 [1,3,7,0,5,0,8,9,6,0,2] [12] [] t169142 = true := by
  decide +kernel
def t169141 : CertTree := (.conflictDup 4 6 9 11)
theorem t169141_ok : checkTreeNode 12 85 13 [1,3,7,0,5,9,8,0,6,12,2] [] [] t169141 = true := by
  decide +kernel
def t169140 : CertTree := (.branch false t192616 [(3,t192617),(9,t192618)])
theorem t169140_ok : checkTreeNode 12 85 13 [1,3,7,0,5,9,8,12,6,0,2] [] [] t169140 = true := by
  dsimp only [t169140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192616_ok,t192617_ok,t192618_ok]
  decide +kernel
def t169139 : CertTree := (.conflictDup 3 5 5 7)
theorem t169139_ok : checkTreeNode 12 85 13 [1,3,7,12,5,9,8,0,6,0,2] [] [] t169139 = true := by
  decide +kernel
def t169138 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t169138_ok : checkTreeNode 12 85 13 [1,3,7,0,5,9,8,0,6,0,2] [12] [] t169138 = true := by
  decide +kernel
def t169137 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t169137_ok : checkTreeNode 12 85 13 [1,3,7,0,5,8,0,9,6,12,2] [] [] t169137 = true := by
  decide +kernel
def t169136 : CertTree := (.advance 4 6 t192615)
theorem t169136_ok : checkTreeNode 12 85 13 [1,3,7,0,5,8,12,9,6,0,2] [] [] t169136 = true := by
  dsimp only [t169136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192615_ok]
  decide +kernel
def t169135 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t169135_ok : checkTreeNode 12 85 13 [1,3,7,12,5,8,0,9,6,0,2] [] [] t169135 = true := by
  decide +kernel
def t169134 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t169134_ok : checkTreeNode 12 85 13 [1,3,7,0,5,8,0,9,6,0,2] [12] [] t169134 = true := by
  decide +kernel
def t169133 : CertTree := (.advance 4 6 t192614)
theorem t169133_ok : checkTreeNode 12 85 13 [1,3,7,0,5,8,9,0,6,12,2] [] [] t169133 = true := by
  dsimp only [t169133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192614_ok]
  decide +kernel
def t169132 : CertTree := (.advance 4 6 t192613)
theorem t169132_ok : checkTreeNode 12 85 13 [1,3,7,0,5,8,9,12,6,0,2] [] [] t169132 = true := by
  dsimp only [t169132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192613_ok]
  decide +kernel
def t169131 : CertTree := (.conflictDup 3 5 5 7)
theorem t169131_ok : checkTreeNode 12 85 13 [1,3,7,12,5,8,9,0,6,0,2] [] [] t169131 = true := by
  decide +kernel
def t169130 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t169130_ok : checkTreeNode 12 85 13 [1,3,7,0,5,8,9,0,6,0,2] [12] [] t169130 = true := by
  decide +kernel
def t169129 : CertTree := (.conflictDup 5 7 7 9)
theorem t169129_ok : checkTreeNode 12 85 13 [1,3,0,11,5,10,8,6,12,7,2] [] [] t169129 = true := by
  decide +kernel
def t169128 : CertTree := (.conflictDup 2 4 4 7)
theorem t169128_ok : checkTreeNode 12 85 13 [1,3,12,11,5,10,8,6,0,7,2] [] [] t169128 = true := by
  decide +kernel
def t169127 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169127_ok : checkTreeNode 12 85 13 [1,3,0,11,5,10,8,6,0,7,2] [12] [] t169127 = true := by
  decide +kernel
def t169126 : CertTree := (.conflictDup 5 7 8 11)
theorem t169126_ok : checkTreeNode 12 85 13 [1,3,0,10,5,12,8,6,11,7,2] [] [] t169126 = true := by
  decide +kernel
def t169125 : CertTree := (.conflictDup 0 4 7 11)
theorem t169125_ok : checkTreeNode 12 85 13 [1,3,12,10,5,0,8,6,11,7,2] [] [] t169125 = true := by
  decide +kernel
def t169124 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169124_ok : checkTreeNode 12 85 13 [1,3,0,10,5,0,8,6,11,7,2] [12] [] t169124 = true := by
  decide +kernel
def t169123 : CertTree := (.conflictDup 5 7 8 10)
theorem t169123_ok : checkTreeNode 12 85 13 [1,3,0,10,5,11,8,6,12,7,2] [] [] t169123 = true := by
  decide +kernel
def t169122 : CertTree := (.conflictDup 1 4 5 8)
theorem t169122_ok : checkTreeNode 12 85 13 [1,3,12,10,5,11,8,6,0,7,2] [] [] t169122 = true := by
  decide +kernel
def t169121 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169121_ok : checkTreeNode 12 85 13 [1,3,0,10,5,11,8,6,0,7,2] [12] [] t169121 = true := by
  decide +kernel
def t169120 : CertTree := (.conflictDup 4 7 7 11)
theorem t169120_ok : checkTreeNode 12 85 13 [1,3,11,0,5,8,12,6,10,7,2] [] [] t169120 = true := by
  decide +kernel
def t169119 : CertTree := (.conflictDup 3 5 8 10)
theorem t169119_ok : checkTreeNode 12 85 13 [1,3,11,12,5,8,0,6,10,7,2] [] [] t169119 = true := by
  decide +kernel
def t169118 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t169118_ok : checkTreeNode 12 85 13 [1,3,11,0,5,8,0,6,10,7,2] [12] [] t169118 = true := by
  decide +kernel
def t169117 : CertTree := (.conflictDup 5 7 7 9)
theorem t169117_ok : checkTreeNode 12 85 13 [1,3,11,0,5,8,10,6,12,7,2] [] [] t169117 = true := by
  decide +kernel
def t169116 : CertTree := (.conflictDup 2 4 4 7)
theorem t169116_ok : checkTreeNode 12 85 13 [1,3,11,12,5,8,10,6,0,7,2] [] [] t169116 = true := by
  decide +kernel
def t169115 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t169115_ok : checkTreeNode 12 85 13 [1,3,11,0,5,8,10,6,0,7,2] [12] [] t169115 = true := by
  decide +kernel
def t169114 : CertTree := (.conflictDup 5 7 8 11)
theorem t169114_ok : checkTreeNode 12 85 13 [1,3,0,10,5,8,12,6,11,7,2] [] [] t169114 = true := by
  decide +kernel
def t169113 : CertTree := (.conflictDup 0 4 7 11)
theorem t169113_ok : checkTreeNode 12 85 13 [1,3,12,10,5,8,0,6,11,7,2] [] [] t169113 = true := by
  decide +kernel
def t169112 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t169112_ok : checkTreeNode 12 85 13 [1,3,0,10,5,8,0,6,11,7,2] [12] [] t169112 = true := by
  decide +kernel
def t169111 : CertTree := (.conflictDup 5 7 8 10)
theorem t169111_ok : checkTreeNode 12 85 13 [1,3,0,10,5,8,11,6,12,7,2] [] [] t169111 = true := by
  decide +kernel
def t169110 : CertTree := (.conflictDup 1 4 5 8)
theorem t169110_ok : checkTreeNode 12 85 13 [1,3,12,10,5,8,11,6,0,7,2] [] [] t169110 = true := by
  decide +kernel
def t169109 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169109_ok : checkTreeNode 12 85 13 [1,3,0,10,5,8,11,6,0,7,2] [12] [] t169109 = true := by
  decide +kernel
def t169108 : CertTree := (.conflictDup 4 6 7 9)
theorem t169108_ok : checkTreeNode 12 85 13 [1,3,0,8,5,12,10,6,11,7,2] [] [] t169108 = true := by
  decide +kernel
def t169107 : CertTree := (.conflictDup 2 4 8 11)
theorem t169107_ok : checkTreeNode 12 85 13 [1,3,12,8,5,0,10,6,11,7,2] [] [] t169107 = true := by
  decide +kernel
def t169106 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169106_ok : checkTreeNode 12 85 13 [1,3,0,8,5,0,10,6,11,7,2] [12] [] t169106 = true := by
  decide +kernel
def t169105 : CertTree := (.conflictDup 2 4 8 10)
theorem t169105_ok : checkTreeNode 12 85 13 [1,3,11,8,5,0,10,6,12,7,2] [] [] t169105 = true := by
  decide +kernel
def t169104 : CertTree := (.conflictDup 0 5 5 8)
theorem t169104_ok : checkTreeNode 12 85 13 [1,3,11,8,5,12,10,6,0,7,2] [] [] t169104 = true := by
  decide +kernel
def t169103 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t169103_ok : checkTreeNode 12 85 13 [1,3,11,8,5,0,10,6,0,7,2] [12] [] t169103 = true := by
  decide +kernel
def t169102 : CertTree := (.conflictDup 6 8 8 10)
theorem t169102_ok : checkTreeNode 12 85 13 [1,3,0,8,5,10,12,6,11,7,2] [] [] t169102 = true := by
  decide +kernel
def t169101 : CertTree := (.conflictDup 2 4 8 11)
theorem t169101_ok : checkTreeNode 12 85 13 [1,3,12,8,5,10,0,6,11,7,2] [] [] t169101 = true := by
  decide +kernel
def t169100 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t169100_ok : checkTreeNode 12 85 13 [1,3,0,8,5,10,0,6,11,7,2] [12] [] t169100 = true := by
  decide +kernel
def t169099 : CertTree := (.conflictDup 5 7 8 11)
theorem t169099_ok : checkTreeNode 12 85 13 [1,3,0,8,5,10,11,6,12,7,2] [] [] t169099 = true := by
  decide +kernel
def t169098 : CertTree := (.conflictDup 1 3 4 6)
theorem t169098_ok : checkTreeNode 12 85 13 [1,3,12,8,5,10,11,6,0,7,2] [] [] t169098 = true := by
  decide +kernel
def t169097 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169097_ok : checkTreeNode 12 85 13 [1,3,0,8,5,10,11,6,0,7,2] [12] [] t169097 = true := by
  decide +kernel
def t169096 : CertTree := (.branch false t192609 [(3,t192610),(5,t192611),(8,t192612)])
theorem t169096_ok : checkTreeNode 12 85 13 [1,3,8,0,5,0,10,6,0,7,2] [] [] t169096 = true := by
  dsimp only [t169096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192609_ok,t192610_ok,t192611_ok,t192612_ok]
  decide +kernel
def t133742 : CertTree := (.conflictDup 4 7 7 10)
theorem t133742_ok : checkTreeNode 12 85 12 [1,3,0,0,5,7,11,9,6,8,2] [] [] t133742 = true := by
  decide +kernel
def t133741 : CertTree := (.conflictDup 3 5 8 11)
theorem t133741_ok : checkTreeNode 12 85 12 [1,3,0,11,5,7,0,9,6,8,2] [] [] t133741 = true := by
  decide +kernel
def t133740 : CertTree := (.conflictDup 1 3 8 10)
theorem t133740_ok : checkTreeNode 12 85 12 [1,3,11,0,5,7,0,9,6,8,2] [] [] t133740 = true := by
  decide +kernel
def t133739 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t133739_ok : checkTreeNode 12 85 12 [1,3,0,0,5,7,0,9,6,8,2] [11] [] t133739 = true := by
  decide +kernel
def t133738 : CertTree := (.advance 4 6 t169156)
theorem t133738_ok : checkTreeNode 12 85 12 [1,3,0,8,5,7,0,10,6,9,2] [] [] t133738 = true := by
  dsimp only [t133738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169156_ok]
  decide +kernel
def t133737 : CertTree := (.conflictDup 3 5 9 11)
theorem t133737_ok : checkTreeNode 12 85 12 [1,3,0,8,5,7,10,9,6,11,2] [] [] t133737 = true := by
  decide +kernel
def t133736 : CertTree := (.conflictDup 0 3 7 9)
theorem t133736_ok : checkTreeNode 12 85 12 [1,3,11,8,5,7,10,9,6,0,2] [] [] t133736 = true := by
  decide +kernel
def t133735 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t133735_ok : checkTreeNode 12 85 12 [1,3,0,8,5,7,10,9,6,0,2] [11] [] t133735 = true := by
  decide +kernel
def t133734 : CertTree := (.advance 3 5 t169155)
theorem t133734_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,11,9,6,8,2] [] [] t133734 = true := by
  dsimp only [t133734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169155_ok]
  decide +kernel
def t133733 : CertTree := (.conflictDup 4 6 8 11)
theorem t133733_ok : checkTreeNode 12 85 12 [1,3,0,7,5,11,0,9,6,8,2] [] [] t133733 = true := by
  decide +kernel
def t133732 : CertTree := (.conflictDup 1 3 8 10)
theorem t133732_ok : checkTreeNode 12 85 12 [1,3,11,7,5,0,0,9,6,8,2] [] [] t133732 = true := by
  decide +kernel
def t133731 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t133731_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,0,9,6,8,2] [11] [] t133731 = true := by
  decide +kernel
def t133730 : CertTree := (.advance 3 5 t169154)
theorem t133730_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,9,11,6,8,2] [] [] t133730 = true := by
  dsimp only [t133730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169154_ok]
  decide +kernel
def t133729 : CertTree := (.conflictDup 4 6 8 11)
theorem t133729_ok : checkTreeNode 12 85 12 [1,3,0,7,5,11,9,0,6,8,2] [] [] t133729 = true := by
  decide +kernel
def t133728 : CertTree := (.conflictDup 1 3 8 10)
theorem t133728_ok : checkTreeNode 12 85 12 [1,3,11,7,5,0,9,0,6,8,2] [] [] t133728 = true := by
  decide +kernel
def t133727 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t133727_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,9,0,6,8,2] [11] [] t133727 = true := by
  decide +kernel
def t133726 : CertTree := (.advance 3 5 t169153)
theorem t133726_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,10,8,6,9,2] [] [] t133726 = true := by
  dsimp only [t133726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169153_ok]
  decide +kernel
def t133725 : CertTree := (.advance 3 5 t169152)
theorem t133725_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,8,10,6,9,2] [] [] t133725 = true := by
  dsimp only [t133725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169152_ok]
  decide +kernel
def t133724 : CertTree := (.conflictDup 5 7 8 10)
theorem t133724_ok : checkTreeNode 12 85 12 [1,3,0,7,5,9,8,10,6,11,2] [] [] t133724 = true := by
  decide +kernel
def t133723 : CertTree := (.conflictDup 2 4 6 8)
theorem t133723_ok : checkTreeNode 12 85 12 [1,3,11,7,5,9,8,10,6,0,2] [] [] t133723 = true := by
  decide +kernel
def t133722 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t133722_ok : checkTreeNode 12 85 12 [1,3,0,7,5,9,8,10,6,0,2] [11] [] t133722 = true := by
  decide +kernel
def t133721 : CertTree := (.advance 3 5 t169151)
theorem t133721_ok : checkTreeNode 12 85 12 [1,3,0,7,5,8,0,10,6,9,2] [] [] t133721 = true := by
  dsimp only [t133721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169151_ok]
  decide +kernel
def t133720 : CertTree := (.advance 3 5 t169150)
theorem t133720_ok : checkTreeNode 12 85 12 [1,3,0,7,5,8,10,0,6,9,2] [] [] t133720 = true := by
  dsimp only [t133720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169150_ok]
  decide +kernel
def t133719 : CertTree := (.conflictDup 4 6 9 11)
theorem t133719_ok : checkTreeNode 12 85 12 [1,3,0,7,5,8,10,9,6,11,2] [] [] t133719 = true := by
  decide +kernel
def t133718 : CertTree := (.conflictDup 0 3 7 9)
theorem t133718_ok : checkTreeNode 12 85 12 [1,3,11,7,5,8,10,9,6,0,2] [] [] t133718 = true := by
  decide +kernel
def t133717 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t133717_ok : checkTreeNode 12 85 12 [1,3,0,7,5,8,10,9,6,0,2] [11] [] t133717 = true := by
  decide +kernel
def t133716 : CertTree := (.conflictDup 4 6 9 11)
theorem t133716_ok : checkTreeNode 12 85 12 [1,3,0,7,5,8,9,10,6,11,2] [] [] t133716 = true := by
  decide +kernel
def t133715 : CertTree := (.conflictDup 0 5 5 8)
theorem t133715_ok : checkTreeNode 12 85 12 [1,3,11,7,5,8,9,10,6,0,2] [] [] t133715 = true := by
  decide +kernel
def t133714 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t133714_ok : checkTreeNode 12 85 12 [1,3,0,7,5,8,9,10,6,0,2] [11] [] t133714 = true := by
  decide +kernel
def t133713 : CertTree := (.branch false t169146 [(3,t169147),(5,t169148),(9,t169149)])
theorem t133713_ok : checkTreeNode 12 85 12 [1,3,7,0,5,0,9,8,6,0,2] [] [] t133713 = true := by
  dsimp only [t133713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169146_ok,t169147_ok,t169148_ok,t169149_ok]
  decide +kernel
def t133712 : CertTree := (.branch false t169142 [(3,t169143),(5,t169144),(9,t169145)])
theorem t133712_ok : checkTreeNode 12 85 12 [1,3,7,0,5,0,8,9,6,0,2] [] [] t133712 = true := by
  dsimp only [t133712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169142_ok,t169143_ok,t169144_ok,t169145_ok]
  decide +kernel
def t133711 : CertTree := (.branch false t169138 [(3,t169139),(7,t169140),(9,t169141)])
theorem t133711_ok : checkTreeNode 12 85 12 [1,3,7,0,5,9,8,0,6,0,2] [] [] t133711 = true := by
  dsimp only [t133711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169138_ok,t169139_ok,t169140_ok,t169141_ok]
  decide +kernel
def t133710 : CertTree := (.branch false t169134 [(3,t169135),(6,t169136),(9,t169137)])
theorem t133710_ok : checkTreeNode 12 85 12 [1,3,7,0,5,8,0,9,6,0,2] [] [] t133710 = true := by
  dsimp only [t133710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169134_ok,t169135_ok,t169136_ok,t169137_ok]
  decide +kernel
def t133709 : CertTree := (.branch false t169130 [(3,t169131),(7,t169132),(9,t169133)])
theorem t133709_ok : checkTreeNode 12 85 12 [1,3,7,0,5,8,9,0,6,0,2] [] [] t133709 = true := by
  dsimp only [t133709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169130_ok,t169131_ok,t169132_ok,t169133_ok]
  decide +kernel
def t133708 : CertTree := (.conflictDup 5 7 7 10)
theorem t133708_ok : checkTreeNode 12 85 12 [1,3,0,0,5,11,10,6,8,7,2] [] [] t133708 = true := by
  decide +kernel
def t133707 : CertTree := (.conflictDup 3 5 6 8)
theorem t133707_ok : checkTreeNode 12 85 12 [1,3,0,11,5,0,10,6,8,7,2] [] [] t133707 = true := by
  decide +kernel
def t133706 : CertTree := (.conflictDup 0 3 8 10)
theorem t133706_ok : checkTreeNode 12 85 12 [1,3,11,0,5,0,10,6,8,7,2] [] [] t133706 = true := by
  decide +kernel
def t133705 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t133705_ok : checkTreeNode 12 85 12 [1,3,0,0,5,0,10,6,8,7,2] [11] [] t133705 = true := by
  decide +kernel
def t133704 : CertTree := (.conflictDup 5 7 8 11)
theorem t133704_ok : checkTreeNode 12 85 12 [1,3,0,0,5,11,8,6,10,7,2] [] [] t133704 = true := by
  decide +kernel
def t133703 : CertTree := (.conflictDup 3 5 7 9)
theorem t133703_ok : checkTreeNode 12 85 12 [1,3,0,11,5,0,8,6,10,7,2] [] [] t133703 = true := by
  decide +kernel
def t133702 : CertTree := (.conflictDup 1 3 6 8)
theorem t133702_ok : checkTreeNode 12 85 12 [1,3,11,0,5,0,8,6,10,7,2] [] [] t133702 = true := by
  decide +kernel
def t133701 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t133701_ok : checkTreeNode 12 85 12 [1,3,0,0,5,0,8,6,10,7,2] [11] [] t133701 = true := by
  decide +kernel
def t133700 : CertTree := (.conflictDup 5 7 8 10)
theorem t133700_ok : checkTreeNode 12 85 12 [1,3,0,0,5,10,8,6,11,7,2] [] [] t133700 = true := by
  decide +kernel
def t133699 : CertTree := (.branch false t169127 [(2,t169128),(8,t169129)])
theorem t133699_ok : checkTreeNode 12 85 12 [1,3,0,11,5,10,8,6,0,7,2] [] [] t133699 = true := by
  dsimp only [t133699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169127_ok,t169128_ok,t169129_ok]
  decide +kernel
def t133698 : CertTree := (.conflictDup 1 3 6 8)
theorem t133698_ok : checkTreeNode 12 85 12 [1,3,11,0,5,10,8,6,0,7,2] [] [] t133698 = true := by
  decide +kernel
def t133697 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t133697_ok : checkTreeNode 12 85 12 [1,3,0,0,5,10,8,6,0,7,2] [11] [] t133697 = true := by
  decide +kernel
def t133696 : CertTree := (.branch false t169124 [(2,t169125),(5,t169126)])
theorem t133696_ok : checkTreeNode 12 85 12 [1,3,0,10,5,0,8,6,11,7,2] [] [] t133696 = true := by
  dsimp only [t133696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169124_ok,t169125_ok,t169126_ok]
  decide +kernel
def t133695 : CertTree := (.branch false t169121 [(2,t169122),(8,t169123)])
theorem t133695_ok : checkTreeNode 12 85 12 [1,3,0,10,5,11,8,6,0,7,2] [] [] t133695 = true := by
  dsimp only [t133695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169121_ok,t169122_ok,t169123_ok]
  decide +kernel
def t133694 : CertTree := (.conflictDup 1 3 6 8)
theorem t133694_ok : checkTreeNode 12 85 12 [1,3,11,10,5,0,8,6,0,7,2] [] [] t133694 = true := by
  decide +kernel
def t133693 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133693_ok : checkTreeNode 12 85 12 [1,3,0,10,5,0,8,6,0,7,2] [11] [] t133693 = true := by
  decide +kernel
def t133692 : CertTree := (.conflictDup 5 7 8 11)
theorem t133692_ok : checkTreeNode 12 85 12 [1,3,0,0,5,8,11,6,10,7,2] [] [] t133692 = true := by
  decide +kernel
def t133691 : CertTree := (.conflictDup 3 5 7 9)
theorem t133691_ok : checkTreeNode 12 85 12 [1,3,0,11,5,8,0,6,10,7,2] [] [] t133691 = true := by
  decide +kernel
def t133690 : CertTree := (.branch false t169118 [(3,t169119),(6,t169120)])
theorem t133690_ok : checkTreeNode 12 85 12 [1,3,11,0,5,8,0,6,10,7,2] [] [] t133690 = true := by
  dsimp only [t133690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169118_ok,t169119_ok,t169120_ok]
  decide +kernel
def t133689 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t133689_ok : checkTreeNode 12 85 12 [1,3,0,0,5,8,0,6,10,7,2] [11] [] t133689 = true := by
  decide +kernel
def t133688 : CertTree := (.conflictDup 5 7 8 10)
theorem t133688_ok : checkTreeNode 12 85 12 [1,3,0,0,5,8,10,6,11,7,2] [] [] t133688 = true := by
  decide +kernel
def t133687 : CertTree := (.conflictDup 3 5 6 8)
theorem t133687_ok : checkTreeNode 12 85 12 [1,3,0,11,5,8,10,6,0,7,2] [] [] t133687 = true := by
  decide +kernel
def t133686 : CertTree := (.branch false t169115 [(3,t169116),(8,t169117)])
theorem t133686_ok : checkTreeNode 12 85 12 [1,3,11,0,5,8,10,6,0,7,2] [] [] t133686 = true := by
  dsimp only [t133686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169115_ok,t169116_ok,t169117_ok]
  decide +kernel
def t133685 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t133685_ok : checkTreeNode 12 85 12 [1,3,0,0,5,8,10,6,0,7,2] [11] [] t133685 = true := by
  decide +kernel
def t133684 : CertTree := (.branch false t169112 [(2,t169113),(6,t169114)])
theorem t133684_ok : checkTreeNode 12 85 12 [1,3,0,10,5,8,0,6,11,7,2] [] [] t133684 = true := by
  dsimp only [t133684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169112_ok,t169113_ok,t169114_ok]
  decide +kernel
def t133683 : CertTree := (.branch false t169109 [(2,t169110),(8,t169111)])
theorem t133683_ok : checkTreeNode 12 85 12 [1,3,0,10,5,8,11,6,0,7,2] [] [] t133683 = true := by
  dsimp only [t133683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169109_ok,t169110_ok,t169111_ok]
  decide +kernel
def t133682 : CertTree := (.conflictDup 0 3 3 5)
theorem t133682_ok : checkTreeNode 12 85 12 [1,3,11,10,5,8,0,6,0,7,2] [] [] t133682 = true := by
  decide +kernel
def t133681 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t133681_ok : checkTreeNode 12 85 12 [1,3,0,10,5,8,0,6,0,7,2] [11] [] t133681 = true := by
  decide +kernel
def t133680 : CertTree := (.conflictDup 6 8 8 10)
theorem t133680_ok : checkTreeNode 12 85 12 [1,3,0,8,5,0,11,6,10,7,2] [] [] t133680 = true := by
  decide +kernel
def t133679 : CertTree := (.conflictDup 4 6 7 9)
theorem t133679_ok : checkTreeNode 12 85 12 [1,3,0,8,5,11,0,6,10,7,2] [] [] t133679 = true := by
  decide +kernel
def t133678 : CertTree := (.conflictDup 2 4 8 11)
theorem t133678_ok : checkTreeNode 12 85 12 [1,3,11,8,5,0,0,6,10,7,2] [] [] t133678 = true := by
  decide +kernel
def t133677 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t133677_ok : checkTreeNode 12 85 12 [1,3,0,8,5,0,0,6,10,7,2] [11] [] t133677 = true := by
  decide +kernel
def t133676 : CertTree := (.branch false t169106 [(2,t169107),(5,t169108)])
theorem t133676_ok : checkTreeNode 12 85 12 [1,3,0,8,5,0,10,6,11,7,2] [] [] t133676 = true := by
  dsimp only [t133676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169106_ok,t169107_ok,t169108_ok]
  decide +kernel
def t133675 : CertTree := (.conflictDup 4 6 6 8)
theorem t133675_ok : checkTreeNode 12 85 12 [1,3,0,8,5,11,10,6,0,7,2] [] [] t133675 = true := by
  decide +kernel
def t133674 : CertTree := (.branch false t169103 [(5,t169104),(8,t169105)])
theorem t133674_ok : checkTreeNode 12 85 12 [1,3,11,8,5,0,10,6,0,7,2] [] [] t133674 = true := by
  dsimp only [t133674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169103_ok,t169104_ok,t169105_ok]
  decide +kernel
def t133673 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133673_ok : checkTreeNode 12 85 12 [1,3,0,8,5,0,10,6,0,7,2] [11] [] t133673 = true := by
  decide +kernel
def t133672 : CertTree := (.branch false t169100 [(2,t169101),(6,t169102)])
theorem t133672_ok : checkTreeNode 12 85 12 [1,3,0,8,5,10,0,6,11,7,2] [] [] t133672 = true := by
  dsimp only [t133672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169100_ok,t169101_ok,t169102_ok]
  decide +kernel
def t133671 : CertTree := (.branch false t169097 [(2,t169098),(8,t169099)])
theorem t133671_ok : checkTreeNode 12 85 12 [1,3,0,8,5,10,11,6,0,7,2] [] [] t133671 = true := by
  dsimp only [t133671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169097_ok,t169098_ok,t169099_ok]
  decide +kernel
def t133670 : CertTree := (.conflictDup 0 3 4 6)
theorem t133670_ok : checkTreeNode 12 85 12 [1,3,11,8,5,10,0,6,0,7,2] [] [] t133670 = true := by
  decide +kernel
def t133669 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t133669_ok : checkTreeNode 12 85 12 [1,3,0,8,5,10,0,6,0,7,2] [11] [] t133669 = true := by
  decide +kernel
def t133668 : CertTree := (.advance 0 3 t169096)
theorem t133668_ok : checkTreeNode 12 85 12 [1,3,8,0,5,0,10,6,0,7,2] [] [] t133668 = true := by
  dsimp only [t133668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169096_ok]
  decide +kernel
def t95433 : CertTree := (.branch false t133739 [(2,t133740),(3,t133741),(6,t133742)])
theorem t95433_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,0,9,6,8,2] [] [] t95433 = true := by
  dsimp only [t95433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133739_ok,t133740_ok,t133741_ok,t133742_ok]
  decide +kernel
def t95432 : CertTree := (.conflictDup 5 7 8 11)
theorem t95432_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,10,8,6,9,2] [] [] t95432 = true := by
  decide +kernel
def t95431 : CertTree := (.conflictDup 3 5 8 10)
theorem t95431_ok : checkTreeNode 12 85 11 [1,3,0,10,5,7,0,8,6,9,2] [] [] t95431 = true := by
  decide +kernel
def t95430 : CertTree := (.conflictDup 0 3 7 9)
theorem t95430_ok : checkTreeNode 12 85 11 [1,3,10,0,5,7,0,8,6,9,2] [] [] t95430 = true := by
  decide +kernel
def t95429 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t95429_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,0,8,6,9,2] [10] [] t95429 = true := by
  decide +kernel
def t95428 : CertTree := (.conflictDup 4 6 9 11)
theorem t95428_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,9,8,6,10,2] [] [] t95428 = true := by
  decide +kernel
def t95427 : CertTree := (.dual 12 [(1,p 0x2e5a922d4816a38b518528a34618830c2)] [])
theorem t95427_ok : checkTreeNode 12 85 11 [1,3,0,10,5,7,9,8,6,0,2] [] [] t95427 = true := by
  decide +kernel
def t95426 : CertTree := (.conflictDup 0 3 7 9)
theorem t95426_ok : checkTreeNode 12 85 11 [1,3,10,0,5,7,9,8,6,0,2] [] [] t95426 = true := by
  decide +kernel
def t95425 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t95425_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,9,8,6,0,2] [10] [] t95425 = true := by
  decide +kernel
def t95424 : CertTree := (.conflictDup 4 6 9 11)
theorem t95424_ok : checkTreeNode 12 85 11 [1,3,0,9,5,7,8,0,6,10,2] [] [] t95424 = true := by
  decide +kernel
def t95423 : CertTree := (.dual 12 [(1,p 0x2e5a922d4816a38b518528a34618830c2)] [])
theorem t95423_ok : checkTreeNode 12 85 11 [1,3,0,9,5,7,8,10,6,0,2] [] [] t95423 = true := by
  decide +kernel
def t95422 : CertTree := (.conflictDup 0 3 3 5)
theorem t95422_ok : checkTreeNode 12 85 11 [1,3,10,9,5,7,8,0,6,0,2] [] [] t95422 = true := by
  decide +kernel
def t95421 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95421_ok : checkTreeNode 12 85 11 [1,3,0,9,5,7,8,0,6,0,2] [10] [] t95421 = true := by
  decide +kernel
def t95420 : CertTree := (.advance 9 11 t133738)
theorem t95420_ok : checkTreeNode 12 85 11 [1,3,0,8,5,7,0,10,6,9,2] [] [] t95420 = true := by
  dsimp only [t95420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133738_ok]
  decide +kernel
def t95419 : CertTree := (.conflictDup 5 7 8 11)
theorem t95419_ok : checkTreeNode 12 85 11 [1,3,0,8,5,7,10,0,6,9,2] [] [] t95419 = true := by
  decide +kernel
def t95418 : CertTree := (.conflictDup 1 3 3 5)
theorem t95418_ok : checkTreeNode 12 85 11 [1,3,10,8,5,7,0,0,6,9,2] [] [] t95418 = true := by
  decide +kernel
def t95417 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t95417_ok : checkTreeNode 12 85 11 [1,3,0,8,5,7,0,0,6,9,2] [10] [] t95417 = true := by
  decide +kernel
def t95416 : CertTree := (.conflictDup 4 6 9 11)
theorem t95416_ok : checkTreeNode 12 85 11 [1,3,0,8,5,7,0,9,6,10,2] [] [] t95416 = true := by
  decide +kernel
def t95415 : CertTree := (.branch false t133735 [(2,t133736),(9,t133737)])
theorem t95415_ok : checkTreeNode 12 85 11 [1,3,0,8,5,7,10,9,6,0,2] [] [] t95415 = true := by
  dsimp only [t95415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133735_ok,t133736_ok,t133737_ok]
  decide +kernel
def t95414 : CertTree := (.conflictDup 1 3 3 5)
theorem t95414_ok : checkTreeNode 12 85 11 [1,3,10,8,5,7,0,9,6,0,2] [] [] t95414 = true := by
  decide +kernel
def t95413 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t95413_ok : checkTreeNode 12 85 11 [1,3,0,8,5,7,0,9,6,0,2] [10] [] t95413 = true := by
  decide +kernel
def t95412 : CertTree := (.conflictDup 4 6 9 11)
theorem t95412_ok : checkTreeNode 12 85 11 [1,3,0,8,5,7,9,0,6,10,2] [] [] t95412 = true := by
  decide +kernel
def t95411 : CertTree := (.conflictDup 5 7 7 9)
theorem t95411_ok : checkTreeNode 12 85 11 [1,3,0,8,5,7,9,10,6,0,2] [] [] t95411 = true := by
  decide +kernel
def t95410 : CertTree := (.conflictDup 1 4 4 7)
theorem t95410_ok : checkTreeNode 12 85 11 [1,3,10,8,5,7,9,0,6,0,2] [] [] t95410 = true := by
  decide +kernel
def t95409 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95409_ok : checkTreeNode 12 85 11 [1,3,0,8,5,7,9,0,6,0,2] [10] [] t95409 = true := by
  decide +kernel
def t95408 : CertTree := (.branch false t133731 [(2,t133732),(5,t133733),(6,t133734)])
theorem t95408_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,0,9,6,8,2] [] [] t95408 = true := by
  dsimp only [t95408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133731_ok,t133732_ok,t133733_ok,t133734_ok]
  decide +kernel
def t95407 : CertTree := (.branch false t133727 [(2,t133728),(5,t133729),(7,t133730)])
theorem t95407_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,9,0,6,8,2] [] [] t95407 = true := by
  dsimp only [t95407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133727_ok,t133728_ok,t133729_ok,t133730_ok]
  decide +kernel
def t95406 : CertTree := (.advance 9 11 t133726)
theorem t95406_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,10,8,6,9,2] [] [] t95406 = true := by
  dsimp only [t95406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133726_ok]
  decide +kernel
def t95405 : CertTree := (.conflictDup 4 6 8 10)
theorem t95405_ok : checkTreeNode 12 85 11 [1,3,0,7,5,10,0,8,6,9,2] [] [] t95405 = true := by
  decide +kernel
def t95404 : CertTree := (.conflictDup 2 4 8 11)
theorem t95404_ok : checkTreeNode 12 85 11 [1,3,10,7,5,0,0,8,6,9,2] [] [] t95404 = true := by
  decide +kernel
def t95403 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t95403_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,0,8,6,9,2] [10] [] t95403 = true := by
  decide +kernel
def t95402 : CertTree := (.conflictDup 3 5 9 11)
theorem t95402_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,9,8,6,10,2] [] [] t95402 = true := by
  decide +kernel
def t95401 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t95401_ok : checkTreeNode 12 85 11 [1,3,0,7,5,10,9,8,6,0,2] [] [] t95401 = true := by
  decide +kernel
def t95400 : CertTree := (.conflictDup 0 3 7 9)
theorem t95400_ok : checkTreeNode 12 85 11 [1,3,10,7,5,0,9,8,6,0,2] [] [] t95400 = true := by
  decide +kernel
def t95399 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t95399_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,9,8,6,0,2] [10] [] t95399 = true := by
  decide +kernel
def t95398 : CertTree := (.advance 9 11 t133725)
theorem t95398_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,8,10,6,9,2] [] [] t95398 = true := by
  dsimp only [t95398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133725_ok]
  decide +kernel
def t95397 : CertTree := (.conflictDup 4 6 8 10)
theorem t95397_ok : checkTreeNode 12 85 11 [1,3,0,7,5,10,8,0,6,9,2] [] [] t95397 = true := by
  decide +kernel
def t95396 : CertTree := (.conflictDup 2 4 8 11)
theorem t95396_ok : checkTreeNode 12 85 11 [1,3,10,7,5,0,8,0,6,9,2] [] [] t95396 = true := by
  decide +kernel
def t95395 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t95395_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,8,0,6,9,2] [10] [] t95395 = true := by
  decide +kernel
def t95394 : CertTree := (.conflictDup 3 5 9 11)
theorem t95394_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,8,9,6,10,2] [] [] t95394 = true := by
  decide +kernel
def t95393 : CertTree := (.conflictDup 4 6 7 9)
theorem t95393_ok : checkTreeNode 12 85 11 [1,3,0,7,5,10,8,9,6,0,2] [] [] t95393 = true := by
  decide +kernel
def t95392 : CertTree := (.conflictDup 2 4 6 8)
theorem t95392_ok : checkTreeNode 12 85 11 [1,3,10,7,5,0,8,9,6,0,2] [] [] t95392 = true := by
  decide +kernel
def t95391 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t95391_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,8,9,6,0,2] [10] [] t95391 = true := by
  decide +kernel
def t95390 : CertTree := (.conflictDup 3 5 9 11)
theorem t95390_ok : checkTreeNode 12 85 11 [1,3,0,7,5,9,8,0,6,10,2] [] [] t95390 = true := by
  decide +kernel
def t95389 : CertTree := (.branch false t133722 [(2,t133723),(9,t133724)])
theorem t95389_ok : checkTreeNode 12 85 11 [1,3,0,7,5,9,8,10,6,0,2] [] [] t95389 = true := by
  dsimp only [t95389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133722_ok,t133723_ok,t133724_ok]
  decide +kernel
def t95388 : CertTree := (.conflictDup 2 4 5 7)
theorem t95388_ok : checkTreeNode 12 85 11 [1,3,10,7,5,9,8,0,6,0,2] [] [] t95388 = true := by
  decide +kernel
def t95387 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95387_ok : checkTreeNode 12 85 11 [1,3,0,7,5,9,8,0,6,0,2] [10] [] t95387 = true := by
  decide +kernel
def t95386 : CertTree := (.advance 9 11 t133721)
theorem t95386_ok : checkTreeNode 12 85 11 [1,3,0,7,5,8,0,10,6,9,2] [] [] t95386 = true := by
  dsimp only [t95386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133721_ok]
  decide +kernel
def t95385 : CertTree := (.advance 9 11 t133720)
theorem t95385_ok : checkTreeNode 12 85 11 [1,3,0,7,5,8,10,0,6,9,2] [] [] t95385 = true := by
  dsimp only [t95385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133720_ok]
  decide +kernel
def t95384 : CertTree := (.conflictDup 2 4 8 11)
theorem t95384_ok : checkTreeNode 12 85 11 [1,3,10,7,5,8,0,0,6,9,2] [] [] t95384 = true := by
  decide +kernel
def t95383 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t95383_ok : checkTreeNode 12 85 11 [1,3,0,7,5,8,0,0,6,9,2] [10] [] t95383 = true := by
  decide +kernel
def t95382 : CertTree := (.conflictDup 3 5 9 11)
theorem t95382_ok : checkTreeNode 12 85 11 [1,3,0,7,5,8,0,9,6,10,2] [] [] t95382 = true := by
  decide +kernel
def t95381 : CertTree := (.branch false t133717 [(2,t133718),(9,t133719)])
theorem t95381_ok : checkTreeNode 12 85 11 [1,3,0,7,5,8,10,9,6,0,2] [] [] t95381 = true := by
  dsimp only [t95381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133717_ok,t133718_ok,t133719_ok]
  decide +kernel
def t95380 : CertTree := (.conflictDup 1 3 4 6)
theorem t95380_ok : checkTreeNode 12 85 11 [1,3,10,7,5,8,0,9,6,0,2] [] [] t95380 = true := by
  decide +kernel
def t95379 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t95379_ok : checkTreeNode 12 85 11 [1,3,0,7,5,8,0,9,6,0,2] [10] [] t95379 = true := by
  decide +kernel
def t95378 : CertTree := (.conflictDup 3 5 9 11)
theorem t95378_ok : checkTreeNode 12 85 11 [1,3,0,7,5,8,9,0,6,10,2] [] [] t95378 = true := by
  decide +kernel
def t95377 : CertTree := (.branch false t133714 [(2,t133715),(9,t133716)])
theorem t95377_ok : checkTreeNode 12 85 11 [1,3,0,7,5,8,9,10,6,0,2] [] [] t95377 = true := by
  dsimp only [t95377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133714_ok,t133715_ok,t133716_ok]
  decide +kernel
def t95376 : CertTree := (.conflictDup 2 4 5 7)
theorem t95376_ok : checkTreeNode 12 85 11 [1,3,10,7,5,8,9,0,6,0,2] [] [] t95376 = true := by
  decide +kernel
def t95375 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95375_ok : checkTreeNode 12 85 11 [1,3,0,7,5,8,9,0,6,0,2] [10] [] t95375 = true := by
  decide +kernel
def t95374 : CertTree := (.advance 0 3 t133713)
theorem t95374_ok : checkTreeNode 12 85 11 [1,3,7,0,5,0,9,8,6,0,2] [] [] t95374 = true := by
  dsimp only [t95374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133713_ok]
  decide +kernel
def t95373 : CertTree := (.advance 0 3 t133712)
theorem t95373_ok : checkTreeNode 12 85 11 [1,3,7,0,5,0,8,9,6,0,2] [] [] t95373 = true := by
  dsimp only [t95373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133712_ok]
  decide +kernel
def t95372 : CertTree := (.advance 0 3 t133711)
theorem t95372_ok : checkTreeNode 12 85 11 [1,3,7,0,5,9,8,0,6,0,2] [] [] t95372 = true := by
  dsimp only [t95372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133711_ok]
  decide +kernel
def t95371 : CertTree := (.advance 0 3 t133710)
theorem t95371_ok : checkTreeNode 12 85 11 [1,3,7,0,5,8,0,9,6,0,2] [] [] t95371 = true := by
  dsimp only [t95371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133710_ok]
  decide +kernel
def t95370 : CertTree := (.advance 0 3 t133709)
theorem t95370_ok : checkTreeNode 12 85 11 [1,3,7,0,5,8,9,0,6,0,2] [] [] t95370 = true := by
  dsimp only [t95370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133709_ok]
  decide +kernel
def t95369 : CertTree := (.branch false t133705 [(2,t133706),(3,t133707),(5,t133708)])
theorem t95369_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,10,6,8,7,2] [] [] t95369 = true := by
  dsimp only [t95369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133705_ok,t133706_ok,t133707_ok,t133708_ok]
  decide +kernel
def t95368 : CertTree := (.conflictDup 4 6 8 10)
theorem t95368_ok : checkTreeNode 12 85 11 [1,3,0,0,5,10,0,6,8,7,2] [] [] t95368 = true := by
  decide +kernel
def t95367 : CertTree := (.conflictDup 3 5 8 10)
theorem t95367_ok : checkTreeNode 12 85 11 [1,3,0,10,5,0,0,6,8,7,2] [] [] t95367 = true := by
  decide +kernel
def t95366 : CertTree := (.conflictDup 0 3 7 9)
theorem t95366_ok : checkTreeNode 12 85 11 [1,3,10,0,5,0,0,6,8,7,2] [] [] t95366 = true := by
  decide +kernel
def t95365 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t95365_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,0,6,8,7,2] [10] [] t95365 = true := by
  decide +kernel
def t95364 : CertTree := (.branch false t133701 [(2,t133702),(3,t133703),(5,t133704)])
theorem t95364_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,8,6,10,7,2] [] [] t95364 = true := by
  dsimp only [t95364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133701_ok,t133702_ok,t133703_ok,t133704_ok]
  decide +kernel
def t95363 : CertTree := (.branch false t133697 [(2,t133698),(3,t133699),(8,t133700)])
theorem t95363_ok : checkTreeNode 12 85 11 [1,3,0,0,5,10,8,6,0,7,2] [] [] t95363 = true := by
  dsimp only [t95363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133697_ok,t133698_ok,t133699_ok,t133700_ok]
  decide +kernel
def t95362 : CertTree := (.branch false t133693 [(2,t133694),(5,t133695),(8,t133696)])
theorem t95362_ok : checkTreeNode 12 85 11 [1,3,0,10,5,0,8,6,0,7,2] [] [] t95362 = true := by
  dsimp only [t95362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133693_ok,t133694_ok,t133695_ok,t133696_ok]
  decide +kernel
def t95361 : CertTree := (.conflictDup 0 3 6 8)
theorem t95361_ok : checkTreeNode 12 85 11 [1,3,10,0,5,0,8,6,0,7,2] [] [] t95361 = true := by
  decide +kernel
def t95360 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t95360_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,8,6,0,7,2] [10] [] t95360 = true := by
  decide +kernel
def t95359 : CertTree := (.branch false t133689 [(2,t133690),(3,t133691),(6,t133692)])
theorem t95359_ok : checkTreeNode 12 85 11 [1,3,0,0,5,8,0,6,10,7,2] [] [] t95359 = true := by
  dsimp only [t95359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133689_ok,t133690_ok,t133691_ok,t133692_ok]
  decide +kernel
def t95358 : CertTree := (.branch false t133685 [(2,t133686),(3,t133687),(8,t133688)])
theorem t95358_ok : checkTreeNode 12 85 11 [1,3,0,0,5,8,10,6,0,7,2] [] [] t95358 = true := by
  dsimp only [t95358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133685_ok,t133686_ok,t133687_ok,t133688_ok]
  decide +kernel
def t95357 : CertTree := (.branch false t133681 [(2,t133682),(6,t133683),(8,t133684)])
theorem t95357_ok : checkTreeNode 12 85 11 [1,3,0,10,5,8,0,6,0,7,2] [] [] t95357 = true := by
  dsimp only [t95357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133681_ok,t133682_ok,t133683_ok,t133684_ok]
  decide +kernel
def t95356 : CertTree := (.conflictDup 1 3 4 6)
theorem t95356_ok : checkTreeNode 12 85 11 [1,3,10,0,5,8,0,6,0,7,2] [] [] t95356 = true := by
  decide +kernel
def t95355 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t95355_ok : checkTreeNode 12 85 11 [1,3,0,0,5,8,0,6,0,7,2] [10] [] t95355 = true := by
  decide +kernel
def t95354 : CertTree := (.branch false t133677 [(2,t133678),(5,t133679),(6,t133680)])
theorem t95354_ok : checkTreeNode 12 85 11 [1,3,0,8,5,0,0,6,10,7,2] [] [] t95354 = true := by
  dsimp only [t95354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133677_ok,t133678_ok,t133679_ok,t133680_ok]
  decide +kernel
def t95353 : CertTree := (.branch false t133673 [(2,t133674),(5,t133675),(8,t133676)])
theorem t95353_ok : checkTreeNode 12 85 11 [1,3,0,8,5,0,10,6,0,7,2] [] [] t95353 = true := by
  dsimp only [t95353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133673_ok,t133674_ok,t133675_ok,t133676_ok]
  decide +kernel
def t95352 : CertTree := (.branch false t133669 [(2,t133670),(6,t133671),(8,t133672)])
theorem t95352_ok : checkTreeNode 12 85 11 [1,3,0,8,5,10,0,6,0,7,2] [] [] t95352 = true := by
  dsimp only [t95352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133669_ok,t133670_ok,t133671_ok,t133672_ok]
  decide +kernel
def t95351 : CertTree := (.conflictDup 1 3 3 5)
theorem t95351_ok : checkTreeNode 12 85 11 [1,3,10,8,5,0,0,6,0,7,2] [] [] t95351 = true := by
  decide +kernel
def t95350 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t95350_ok : checkTreeNode 12 85 11 [1,3,0,8,5,0,0,6,0,7,2] [10] [] t95350 = true := by
  decide +kernel
def t95349 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t95349_ok : checkTreeNode 12 85 11 [1,3,8,0,5,0,0,6,10,7,2] [] [] t95349 = true := by
  decide +kernel
def t95348 : CertTree := (.advance 1 3 t133668)
theorem t95348_ok : checkTreeNode 12 85 11 [1,3,8,0,5,0,10,6,0,7,2] [] [] t95348 = true := by
  dsimp only [t95348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133668_ok]
  decide +kernel
def t95347 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t95347_ok : checkTreeNode 12 85 11 [1,3,8,0,5,10,0,6,0,7,2] [] [] t95347 = true := by
  decide +kernel
def t95346 : CertTree := (.dual 10003 [(1429,p 0xb9694134473143188),(1428,p 0x1e318c)] [])
theorem t95346_ok : checkTreeNode 12 85 11 [1,3,8,10,5,0,0,6,0,7,2] [] [] t95346 = true := by
  decide +kernel
def t95345 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t95345_ok : checkTreeNode 12 85 11 [1,3,8,0,5,0,0,6,0,7,2] [10] [] t95345 = true := by
  decide +kernel
def t58267 : CertTree := (.advance 9 11 t95433)
theorem t58267_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,0,9,6,8,2] [] [] t58267 = true := by
  dsimp only [t58267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95433_ok]
  decide +kernel
def t58266 : CertTree := (.conflictDup 5 7 8 11)
theorem t58266_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,9,0,6,8,2] [] [] t58266 = true := by
  decide +kernel
def t58265 : CertTree := (.conflictDup 3 5 8 10)
theorem t58265_ok : checkTreeNode 12 85 10 [1,3,0,9,5,7,0,0,6,8,2] [] [] t58265 = true := by
  decide +kernel
def t58264 : CertTree := (.conflictDup 1 3 4 6)
theorem t58264_ok : checkTreeNode 12 85 10 [1,3,9,0,5,7,0,0,6,8,2] [] [] t58264 = true := by
  decide +kernel
def t58263 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t58263_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,0,0,6,8,2] [9] [] t58263 = true := by
  decide +kernel
def t58262 : CertTree := (.branch false t95429 [(2,t95430),(3,t95431),(6,t95432)])
theorem t58262_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,0,8,6,9,2] [] [] t58262 = true := by
  dsimp only [t58262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95429_ok,t95430_ok,t95431_ok,t95432_ok]
  decide +kernel
def t58261 : CertTree := (.branch false t95425 [(2,t95426),(3,t95427),(9,t95428)])
theorem t58261_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,9,8,6,0,2] [] [] t58261 = true := by
  dsimp only [t58261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95425_ok,t95426_ok,t95427_ok,t95428_ok]
  decide +kernel
def t58260 : CertTree := (.conflictDup 3 5 7 9)
theorem t58260_ok : checkTreeNode 12 85 10 [1,3,0,9,5,7,0,8,6,0,2] [] [] t58260 = true := by
  decide +kernel
def t58259 : CertTree := (.conflictDup 1 3 4 6)
theorem t58259_ok : checkTreeNode 12 85 10 [1,3,9,0,5,7,0,8,6,0,2] [] [] t58259 = true := by
  decide +kernel
def t58258 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t58258_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,0,8,6,0,2] [9] [] t58258 = true := by
  decide +kernel
def t58257 : CertTree := (.conflictDup 5 7 8 10)
theorem t58257_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,8,0,6,9,2] [] [] t58257 = true := by
  decide +kernel
def t58256 : CertTree := (.conflictDup 5 7 7 9)
theorem t58256_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,8,9,6,0,2] [] [] t58256 = true := by
  decide +kernel
def t58255 : CertTree := (.branch false t95421 [(2,t95422),(7,t95423),(9,t95424)])
theorem t58255_ok : checkTreeNode 12 85 10 [1,3,0,9,5,7,8,0,6,0,2] [] [] t58255 = true := by
  dsimp only [t58255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95421_ok,t95422_ok,t95423_ok,t95424_ok]
  decide +kernel
def t58254 : CertTree := (.conflictDup 1 3 4 6)
theorem t58254_ok : checkTreeNode 12 85 10 [1,3,9,0,5,7,8,0,6,0,2] [] [] t58254 = true := by
  decide +kernel
def t58253 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t58253_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,8,0,6,0,2] [9] [] t58253 = true := by
  decide +kernel
def t58252 : CertTree := (.branch false t95417 [(2,t95418),(6,t95419),(7,t95420)])
theorem t58252_ok : checkTreeNode 12 85 10 [1,3,0,8,5,7,0,0,6,9,2] [] [] t58252 = true := by
  dsimp only [t58252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95417_ok,t95418_ok,t95419_ok,t95420_ok]
  decide +kernel
def t58251 : CertTree := (.branch false t95413 [(2,t95414),(6,t95415),(9,t95416)])
theorem t58251_ok : checkTreeNode 12 85 10 [1,3,0,8,5,7,0,9,6,0,2] [] [] t58251 = true := by
  dsimp only [t58251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95413_ok,t95414_ok,t95415_ok,t95416_ok]
  decide +kernel
def t58250 : CertTree := (.branch false t95409 [(2,t95410),(7,t95411),(9,t95412)])
theorem t58250_ok : checkTreeNode 12 85 10 [1,3,0,8,5,7,9,0,6,0,2] [] [] t58250 = true := by
  dsimp only [t58250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95409_ok,t95410_ok,t95411_ok,t95412_ok]
  decide +kernel
def t58249 : CertTree := (.conflictDup 1 3 4 6)
theorem t58249_ok : checkTreeNode 12 85 10 [1,3,9,8,5,7,0,0,6,0,2] [] [] t58249 = true := by
  decide +kernel
def t58248 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t58248_ok : checkTreeNode 12 85 10 [1,3,0,8,5,7,0,0,6,0,2] [9] [] t58248 = true := by
  decide +kernel
def t58247 : CertTree := (.advance 9 11 t95408)
theorem t58247_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,0,9,6,8,2] [] [] t58247 = true := by
  dsimp only [t58247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95408_ok]
  decide +kernel
def t58246 : CertTree := (.advance 9 11 t95407)
theorem t58246_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,9,0,6,8,2] [] [] t58246 = true := by
  dsimp only [t58246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95407_ok]
  decide +kernel
def t58245 : CertTree := (.conflictDup 4 6 8 10)
theorem t58245_ok : checkTreeNode 12 85 10 [1,3,0,7,5,9,0,0,6,8,2] [] [] t58245 = true := by
  decide +kernel
def t58244 : CertTree := (.conflictDup 2 4 8 11)
theorem t58244_ok : checkTreeNode 12 85 10 [1,3,9,7,5,0,0,0,6,8,2] [] [] t58244 = true := by
  decide +kernel
def t58243 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t58243_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,0,0,6,8,2] [9] [] t58243 = true := by
  decide +kernel
def t58242 : CertTree := (.branch false t95403 [(2,t95404),(5,t95405),(6,t95406)])
theorem t58242_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,0,8,6,9,2] [] [] t58242 = true := by
  dsimp only [t58242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95403_ok,t95404_ok,t95405_ok,t95406_ok]
  decide +kernel
def t58241 : CertTree := (.branch false t95399 [(2,t95400),(5,t95401),(9,t95402)])
theorem t58241_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,9,8,6,0,2] [] [] t58241 = true := by
  dsimp only [t58241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95399_ok,t95400_ok,t95401_ok,t95402_ok]
  decide +kernel
def t58240 : CertTree := (.conflictDup 4 6 7 9)
theorem t58240_ok : checkTreeNode 12 85 10 [1,3,0,7,5,9,0,8,6,0,2] [] [] t58240 = true := by
  decide +kernel
def t58239 : CertTree := (.conflictDup 1 3 3 5)
theorem t58239_ok : checkTreeNode 12 85 10 [1,3,9,7,5,0,0,8,6,0,2] [] [] t58239 = true := by
  decide +kernel
def t58238 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t58238_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,0,8,6,0,2] [9] [] t58238 = true := by
  decide +kernel
def t58237 : CertTree := (.branch false t95395 [(2,t95396),(5,t95397),(7,t95398)])
theorem t58237_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,8,0,6,9,2] [] [] t58237 = true := by
  dsimp only [t58237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95395_ok,t95396_ok,t95397_ok,t95398_ok]
  decide +kernel
def t58236 : CertTree := (.branch false t95391 [(2,t95392),(5,t95393),(9,t95394)])
theorem t58236_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,8,9,6,0,2] [] [] t58236 = true := by
  dsimp only [t58236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95391_ok,t95392_ok,t95393_ok,t95394_ok]
  decide +kernel
def t58235 : CertTree := (.branch false t95387 [(2,t95388),(7,t95389),(9,t95390)])
theorem t58235_ok : checkTreeNode 12 85 10 [1,3,0,7,5,9,8,0,6,0,2] [] [] t58235 = true := by
  dsimp only [t58235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95387_ok,t95388_ok,t95389_ok,t95390_ok]
  decide +kernel
def t58234 : CertTree := (.conflictDup 1 3 3 5)
theorem t58234_ok : checkTreeNode 12 85 10 [1,3,9,7,5,0,8,0,6,0,2] [] [] t58234 = true := by
  decide +kernel
def t58233 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t58233_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,8,0,6,0,2] [9] [] t58233 = true := by
  decide +kernel
def t58232 : CertTree := (.branch false t95383 [(2,t95384),(6,t95385),(7,t95386)])
theorem t58232_ok : checkTreeNode 12 85 10 [1,3,0,7,5,8,0,0,6,9,2] [] [] t58232 = true := by
  dsimp only [t58232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95383_ok,t95384_ok,t95385_ok,t95386_ok]
  decide +kernel
def t58231 : CertTree := (.branch false t95379 [(2,t95380),(6,t95381),(9,t95382)])
theorem t58231_ok : checkTreeNode 12 85 10 [1,3,0,7,5,8,0,9,6,0,2] [] [] t58231 = true := by
  dsimp only [t58231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95379_ok,t95380_ok,t95381_ok,t95382_ok]
  decide +kernel
def t58230 : CertTree := (.branch false t95375 [(2,t95376),(7,t95377),(9,t95378)])
theorem t58230_ok : checkTreeNode 12 85 10 [1,3,0,7,5,8,9,0,6,0,2] [] [] t58230 = true := by
  dsimp only [t58230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95375_ok,t95376_ok,t95377_ok,t95378_ok]
  decide +kernel
def t58229 : CertTree := (.conflictDup 0 3 4 6)
theorem t58229_ok : checkTreeNode 12 85 10 [1,3,9,7,5,8,0,0,6,0,2] [] [] t58229 = true := by
  decide +kernel
def t58228 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t58228_ok : checkTreeNode 12 85 10 [1,3,0,7,5,8,0,0,6,0,2] [9] [] t58228 = true := by
  decide +kernel
def t58227 : CertTree := (.conflictDup 0 3 9 11)
theorem t58227_ok : checkTreeNode 12 85 10 [1,3,7,0,5,0,0,8,6,9,2] [] [] t58227 = true := by
  decide +kernel
def t58226 : CertTree := (.advance 1 3 t95374)
theorem t58226_ok : checkTreeNode 12 85 10 [1,3,7,0,5,0,9,8,6,0,2] [] [] t58226 = true := by
  dsimp only [t58226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95374_ok]
  decide +kernel
def t58225 : CertTree := (.conflictDup 4 6 7 9)
theorem t58225_ok : checkTreeNode 12 85 10 [1,3,7,0,5,9,0,8,6,0,2] [] [] t58225 = true := by
  decide +kernel
def t58224 : CertTree := (.conflictDup 3 5 7 9)
theorem t58224_ok : checkTreeNode 12 85 10 [1,3,7,9,5,0,0,8,6,0,2] [] [] t58224 = true := by
  decide +kernel
def t58223 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t58223_ok : checkTreeNode 12 85 10 [1,3,7,0,5,0,0,8,6,0,2] [9] [] t58223 = true := by
  decide +kernel
def t58222 : CertTree := (.conflictDup 0 3 9 11)
theorem t58222_ok : checkTreeNode 12 85 10 [1,3,7,0,5,0,8,0,6,9,2] [] [] t58222 = true := by
  decide +kernel
def t58221 : CertTree := (.advance 1 3 t95373)
theorem t58221_ok : checkTreeNode 12 85 10 [1,3,7,0,5,0,8,9,6,0,2] [] [] t58221 = true := by
  dsimp only [t58221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95373_ok]
  decide +kernel
def t58220 : CertTree := (.advance 1 3 t95372)
theorem t58220_ok : checkTreeNode 12 85 10 [1,3,7,0,5,9,8,0,6,0,2] [] [] t58220 = true := by
  dsimp only [t58220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95372_ok]
  decide +kernel
def t58219 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t58219_ok : checkTreeNode 12 85 10 [1,3,7,9,5,0,8,0,6,0,2] [] [] t58219 = true := by
  decide +kernel
def t58218 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t58218_ok : checkTreeNode 12 85 10 [1,3,7,0,5,0,8,0,6,0,2] [9] [] t58218 = true := by
  decide +kernel
def t58217 : CertTree := (.conflictDup 0 3 9 11)
theorem t58217_ok : checkTreeNode 12 85 10 [1,3,7,0,5,8,0,0,6,9,2] [] [] t58217 = true := by
  decide +kernel
def t58216 : CertTree := (.advance 1 3 t95371)
theorem t58216_ok : checkTreeNode 12 85 10 [1,3,7,0,5,8,0,9,6,0,2] [] [] t58216 = true := by
  dsimp only [t58216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95371_ok]
  decide +kernel
def t58215 : CertTree := (.advance 1 3 t95370)
theorem t58215_ok : checkTreeNode 12 85 10 [1,3,7,0,5,8,9,0,6,0,2] [] [] t58215 = true := by
  dsimp only [t58215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95370_ok]
  decide +kernel
def t58214 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t58214_ok : checkTreeNode 12 85 10 [1,3,7,9,5,8,0,0,6,0,2] [] [] t58214 = true := by
  decide +kernel
def t58213 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t58213_ok : checkTreeNode 12 85 10 [1,3,7,0,5,8,0,0,6,0,2] [9] [] t58213 = true := by
  decide +kernel
def t58212 : CertTree := (.branch false t95365 [(2,t95366),(3,t95367),(5,t95368),(6,t95369)])
theorem t58212_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,0,6,8,7,2] [] [] t58212 = true := by
  dsimp only [t58212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95365_ok,t95366_ok,t95367_ok,t95368_ok,t95369_ok]
  decide +kernel
def t58211 : CertTree := (.branch false t95360 [(2,t95361),(3,t95362),(5,t95363),(8,t95364)])
theorem t58211_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,8,6,0,7,2] [] [] t58211 = true := by
  dsimp only [t58211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95360_ok,t95361_ok,t95362_ok,t95363_ok,t95364_ok]
  decide +kernel
def t58210 : CertTree := (.branch false t95355 [(2,t95356),(3,t95357),(6,t95358),(8,t95359)])
theorem t58210_ok : checkTreeNode 12 85 10 [1,3,0,0,5,8,0,6,0,7,2] [] [] t58210 = true := by
  dsimp only [t58210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95355_ok,t95356_ok,t95357_ok,t95358_ok,t95359_ok]
  decide +kernel
def t58209 : CertTree := (.branch false t95350 [(2,t95351),(5,t95352),(6,t95353),(8,t95354)])
theorem t58209_ok : checkTreeNode 12 85 10 [1,3,0,8,5,0,0,6,0,7,2] [] [] t58209 = true := by
  dsimp only [t58209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95350_ok,t95351_ok,t95352_ok,t95353_ok,t95354_ok]
  decide +kernel
def t58208 : CertTree := (.branch false t95345 [(3,t95346),(5,t95347),(6,t95348),(8,t95349)])
theorem t58208_ok : checkTreeNode 12 85 10 [1,3,8,0,5,0,0,6,0,7,2] [] [] t58208 = true := by
  dsimp only [t58208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95345_ok,t95346_ok,t95347_ok,t95348_ok,t95349_ok]
  decide +kernel
def t30969 : CertTree := (.branch false t58263 [(2,t58264),(3,t58265),(6,t58266),(7,t58267)])
theorem t30969_ok : checkTreeNode 12 85 9 [1,3,0,0,5,7,0,0,6,8,2] [] [] t30969 = true := by
  dsimp only [t30969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58263_ok,t58264_ok,t58265_ok,t58266_ok,t58267_ok]
  decide +kernel
def t30968 : CertTree := (.branch false t58258 [(2,t58259),(3,t58260),(6,t58261),(9,t58262)])
theorem t30968_ok : checkTreeNode 12 85 9 [1,3,0,0,5,7,0,8,6,0,2] [] [] t30968 = true := by
  dsimp only [t30968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58258_ok,t58259_ok,t58260_ok,t58261_ok,t58262_ok]
  decide +kernel
def t30967 : CertTree := (.branch false t58253 [(2,t58254),(3,t58255),(7,t58256),(9,t58257)])
theorem t30967_ok : checkTreeNode 12 85 9 [1,3,0,0,5,7,8,0,6,0,2] [] [] t30967 = true := by
  dsimp only [t30967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58253_ok,t58254_ok,t58255_ok,t58256_ok,t58257_ok]
  decide +kernel
def t30966 : CertTree := (.branch false t58248 [(2,t58249),(6,t58250),(7,t58251),(9,t58252)])
theorem t30966_ok : checkTreeNode 12 85 9 [1,3,0,8,5,7,0,0,6,0,2] [] [] t30966 = true := by
  dsimp only [t30966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58248_ok,t58249_ok,t58250_ok,t58251_ok,t58252_ok]
  decide +kernel
def t30965 : CertTree := (.conflictDup 0 3 4 6)
theorem t30965_ok : checkTreeNode 12 85 9 [1,3,8,0,5,7,0,0,6,0,2] [] [] t30965 = true := by
  decide +kernel
def t30964 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t30964_ok : checkTreeNode 12 85 9 [1,3,0,0,5,7,0,0,6,0,2] [8] [] t30964 = true := by
  decide +kernel
def t30963 : CertTree := (.branch false t58243 [(2,t58244),(5,t58245),(6,t58246),(7,t58247)])
theorem t30963_ok : checkTreeNode 12 85 9 [1,3,0,7,5,0,0,0,6,8,2] [] [] t30963 = true := by
  dsimp only [t30963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58243_ok,t58244_ok,t58245_ok,t58246_ok,t58247_ok]
  decide +kernel
def t30962 : CertTree := (.branch false t58238 [(2,t58239),(5,t58240),(6,t58241),(9,t58242)])
theorem t30962_ok : checkTreeNode 12 85 9 [1,3,0,7,5,0,0,8,6,0,2] [] [] t30962 = true := by
  dsimp only [t30962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58238_ok,t58239_ok,t58240_ok,t58241_ok,t58242_ok]
  decide +kernel
def t30961 : CertTree := (.branch false t58233 [(2,t58234),(5,t58235),(7,t58236),(9,t58237)])
theorem t30961_ok : checkTreeNode 12 85 9 [1,3,0,7,5,0,8,0,6,0,2] [] [] t30961 = true := by
  dsimp only [t30961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58233_ok,t58234_ok,t58235_ok,t58236_ok,t58237_ok]
  decide +kernel
def t30960 : CertTree := (.branch false t58228 [(2,t58229),(6,t58230),(7,t58231),(9,t58232)])
theorem t30960_ok : checkTreeNode 12 85 9 [1,3,0,7,5,8,0,0,6,0,2] [] [] t30960 = true := by
  dsimp only [t30960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58228_ok,t58229_ok,t58230_ok,t58231_ok,t58232_ok]
  decide +kernel
def t30959 : CertTree := (.conflictDup 0 3 3 5)
theorem t30959_ok : checkTreeNode 12 85 9 [1,3,8,7,5,0,0,0,6,0,2] [] [] t30959 = true := by
  decide +kernel
def t30958 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t30958_ok : checkTreeNode 12 85 9 [1,3,0,7,5,0,0,0,6,0,2] [8] [] t30958 = true := by
  decide +kernel
def t30957 : CertTree := (.conflictDup 1 3 9 11)
theorem t30957_ok : checkTreeNode 12 85 9 [1,3,7,0,5,0,0,0,6,8,2] [] [] t30957 = true := by
  decide +kernel
def t30956 : CertTree := (.branch false t58223 [(3,t58224),(5,t58225),(6,t58226),(9,t58227)])
theorem t30956_ok : checkTreeNode 12 85 9 [1,3,7,0,5,0,0,8,6,0,2] [] [] t30956 = true := by
  dsimp only [t30956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58223_ok,t58224_ok,t58225_ok,t58226_ok,t58227_ok]
  decide +kernel
def t30955 : CertTree := (.branch false t58218 [(3,t58219),(5,t58220),(7,t58221),(9,t58222)])
theorem t30955_ok : checkTreeNode 12 85 9 [1,3,7,0,5,0,8,0,6,0,2] [] [] t30955 = true := by
  dsimp only [t30955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58218_ok,t58219_ok,t58220_ok,t58221_ok,t58222_ok]
  decide +kernel
def t30954 : CertTree := (.branch false t58213 [(3,t58214),(6,t58215),(7,t58216),(9,t58217)])
theorem t30954_ok : checkTreeNode 12 85 9 [1,3,7,0,5,8,0,0,6,0,2] [] [] t30954 = true := by
  dsimp only [t30954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58213_ok,t58214_ok,t58215_ok,t58216_ok,t58217_ok]
  decide +kernel
def t30953 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t30953_ok : checkTreeNode 12 85 9 [1,3,7,8,5,0,0,0,6,0,2] [] [] t30953 = true := by
  decide +kernel
def t30952 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t30952_ok : checkTreeNode 12 85 9 [1,3,7,0,5,0,0,0,6,0,2] [8] [] t30952 = true := by
  decide +kernel
def t30951 : CertTree := (.advance 9 11 t58212)
theorem t30951_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,0,6,8,7,2] [] [] t30951 = true := by
  dsimp only [t30951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58212_ok]
  decide +kernel
def t30950 : CertTree := (.advance 9 11 t58211)
theorem t30950_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,8,6,0,7,2] [] [] t30950 = true := by
  dsimp only [t30950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58211_ok]
  decide +kernel
def t30949 : CertTree := (.advance 9 11 t58210)
theorem t30949_ok : checkTreeNode 12 85 9 [1,3,0,0,5,8,0,6,0,7,2] [] [] t30949 = true := by
  dsimp only [t30949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58210_ok]
  decide +kernel
def t30948 : CertTree := (.advance 9 11 t58209)
theorem t30948_ok : checkTreeNode 12 85 9 [1,3,0,8,5,0,0,6,0,7,2] [] [] t30948 = true := by
  dsimp only [t30948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58209_ok]
  decide +kernel
def t30947 : CertTree := (.advance 9 11 t58208)
theorem t30947_ok : checkTreeNode 12 85 9 [1,3,8,0,5,0,0,6,0,7,2] [] [] t30947 = true := by
  dsimp only [t30947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58208_ok]
  decide +kernel
def t30946 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t30946_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,0,6,0,7,2] [8] [] t30946 = true := by
  decide +kernel
def t15515 : CertTree := (.branch false t30964 [(2,t30965),(3,t30966),(6,t30967),(7,t30968),(9,t30969)])
theorem t15515_ok : checkTreeNode 12 85 8 [1,3,0,0,5,7,0,0,6,0,2] [] [] t15515 = true := by
  dsimp only [t15515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30964_ok,t30965_ok,t30966_ok,t30967_ok,t30968_ok,t30969_ok]
  decide +kernel
def t15514 : CertTree := (.branch false t30958 [(2,t30959),(5,t30960),(6,t30961),(7,t30962),(9,t30963)])
theorem t15514_ok : checkTreeNode 12 85 8 [1,3,0,7,5,0,0,0,6,0,2] [] [] t15514 = true := by
  dsimp only [t15514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30958_ok,t30959_ok,t30960_ok,t30961_ok,t30962_ok,t30963_ok]
  decide +kernel
def t15513 : CertTree := (.branch false t30952 [(3,t30953),(5,t30954),(6,t30955),(7,t30956),(9,t30957)])
theorem t15513_ok : checkTreeNode 12 85 8 [1,3,7,0,5,0,0,0,6,0,2] [] [] t15513 = true := by
  dsimp only [t15513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30952_ok,t30953_ok,t30954_ok,t30955_ok,t30956_ok,t30957_ok]
  decide +kernel
def t15512 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t15512_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,0,0,6,0,2] [7] [] t15512 = true := by
  decide +kernel
def t15511 : CertTree := (.branch false t30946 [(2,t30947),(3,t30948),(5,t30949),(6,t30950),(8,t30951)])
theorem t15511_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,0,6,0,7,2] [] [] t15511 = true := by
  dsimp only [t15511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30946_ok,t30947_ok,t30948_ok,t30949_ok,t30950_ok,t30951_ok]
  decide +kernel
end Pure12L85
