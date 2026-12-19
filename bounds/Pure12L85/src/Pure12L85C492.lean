import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t187851 : CertTree := (.conflictDup 4 7 8 10)
theorem t187851_ok : checkTreeNode 12 85 14 [1,3,12,0,2,7,10,8,13,6,5] [] [] t187851 = true := by
  decide +kernel
def t187850 : CertTree := (.conflictDup 2 4 5 8)
theorem t187850_ok : checkTreeNode 12 85 14 [1,3,12,13,2,7,10,8,0,6,5] [] [] t187850 = true := by
  decide +kernel
def t187849 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t187849_ok : checkTreeNode 12 85 14 [1,3,12,0,2,7,10,8,0,6,5] [13] [] t187849 = true := by
  decide +kernel
def t160516 : CertTree := (.conflictDup 5 7 8 11)
theorem t160516_ok : checkTreeNode 12 85 13 [1,3,0,0,2,8,12,7,9,6,5] [] [] t160516 = true := by
  decide +kernel
def t160515 : CertTree := (.conflictDup 3 6 7 10)
theorem t160515_ok : checkTreeNode 12 85 13 [1,3,0,12,2,8,0,7,9,6,5] [] [] t160515 = true := by
  decide +kernel
def t160514 : CertTree := (.conflictDup 1 3 8 10)
theorem t160514_ok : checkTreeNode 12 85 13 [1,3,12,0,2,8,0,7,9,6,5] [] [] t160514 = true := by
  decide +kernel
def t160513 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t160513_ok : checkTreeNode 12 85 13 [1,3,0,0,2,8,0,7,9,6,5] [12] [] t160513 = true := by
  decide +kernel
def t160512 : CertTree := (.conflictDup 4 7 7 9)
theorem t160512_ok : checkTreeNode 12 85 13 [1,3,0,0,2,8,9,7,12,6,5] [] [] t160512 = true := by
  decide +kernel
def t160511 : CertTree := (.dual 9996 [(667,p 0x172d281693894984a4a34618830c2),(166,p 0x5cb4a04a4e34618830c2)] [])
theorem t160511_ok : checkTreeNode 12 85 13 [1,3,0,12,2,8,9,7,0,6,5] [] [] t160511 = true := by
  decide +kernel
def t160510 : CertTree := (.conflictDup 0 3 6 8)
theorem t160510_ok : checkTreeNode 12 85 13 [1,3,12,0,2,8,9,7,0,6,5] [] [] t160510 = true := by
  decide +kernel
def t160509 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t160509_ok : checkTreeNode 12 85 13 [1,3,0,0,2,8,9,7,0,6,5] [12] [] t160509 = true := by
  decide +kernel
def t160508 : CertTree := (.conflictDup 5 7 8 11)
theorem t160508_ok : checkTreeNode 12 85 13 [1,3,0,0,2,7,12,10,8,6,5] [] [] t160508 = true := by
  decide +kernel
def t160507 : CertTree := (.conflictDup 3 5 8 10)
theorem t160507_ok : checkTreeNode 12 85 13 [1,3,0,12,2,7,0,10,8,6,5] [] [] t160507 = true := by
  decide +kernel
def t160506 : CertTree := (.dual 2 [(1,p 0x739c2908),(1,p 0x39ce)] [])
theorem t160506_ok : checkTreeNode 12 85 13 [1,3,12,0,2,7,0,10,8,6,5] [] [] t160506 = true := by
  decide +kernel
def t160505 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t160505_ok : checkTreeNode 12 85 13 [1,3,0,0,2,7,0,10,8,6,5] [12] [] t160505 = true := by
  decide +kernel
def t160504 : CertTree := (.conflictDup 4 7 8 11)
theorem t160504_ok : checkTreeNode 12 85 13 [1,3,0,0,2,7,12,8,10,6,5] [] [] t160504 = true := by
  decide +kernel
def t160503 : CertTree := (.conflictDup 3 6 8 11)
theorem t160503_ok : checkTreeNode 12 85 13 [1,3,0,12,2,7,0,8,10,6,5] [] [] t160503 = true := by
  decide +kernel
def t160502 : CertTree := (.conflictDup 0 3 8 10)
theorem t160502_ok : checkTreeNode 12 85 13 [1,3,12,0,2,7,0,8,10,6,5] [] [] t160502 = true := by
  decide +kernel
def t160501 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t160501_ok : checkTreeNode 12 85 13 [1,3,0,0,2,7,0,8,10,6,5] [12] [] t160501 = true := by
  decide +kernel
def t160500 : CertTree := (.conflictDup 6 8 8 10)
theorem t160500_ok : checkTreeNode 12 85 13 [1,3,0,0,2,7,10,8,12,6,5] [] [] t160500 = true := by
  decide +kernel
def t160499 : CertTree := (.dual 9996 [(667,p 0x172d281693894984a4a34618830c2),(166,p 0x5cb4a04a4e34618830c2)] [])
theorem t160499_ok : checkTreeNode 12 85 13 [1,3,0,12,2,7,10,8,0,6,5] [] [] t160499 = true := by
  decide +kernel
def t160498 : CertTree := (.branch false t187849 [(3,t187850),(8,t187851)])
theorem t160498_ok : checkTreeNode 12 85 13 [1,3,12,0,2,7,10,8,0,6,5] [] [] t160498 = true := by
  dsimp only [t160498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187849_ok,t187850_ok,t187851_ok]
  decide +kernel
def t160497 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t160497_ok : checkTreeNode 12 85 13 [1,3,0,0,2,7,10,8,0,6,5] [12] [] t160497 = true := by
  decide +kernel
def t122189 : CertTree := (.branch false t160513 [(2,t160514),(3,t160515),(6,t160516)])
theorem t122189_ok : checkTreeNode 12 85 12 [1,3,0,0,2,8,0,7,9,6,5] [] [] t122189 = true := by
  dsimp only [t122189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160513_ok,t160514_ok,t160515_ok,t160516_ok]
  decide +kernel
def t122188 : CertTree := (.branch false t160509 [(2,t160510),(3,t160511),(8,t160512)])
theorem t122188_ok : checkTreeNode 12 85 12 [1,3,0,0,2,8,9,7,0,6,5] [] [] t122188 = true := by
  dsimp only [t122188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160509_ok,t160510_ok,t160511_ok,t160512_ok]
  decide +kernel
def t122187 : CertTree := (.branch false t160505 [(2,t160506),(3,t160507),(6,t160508)])
theorem t122187_ok : checkTreeNode 12 85 12 [1,3,0,0,2,7,0,10,8,6,5] [] [] t122187 = true := by
  dsimp only [t122187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160505_ok,t160506_ok,t160507_ok,t160508_ok]
  decide +kernel
def t122186 : CertTree := (.branch false t160501 [(2,t160502),(3,t160503),(6,t160504)])
theorem t122186_ok : checkTreeNode 12 85 12 [1,3,0,0,2,7,0,8,10,6,5] [] [] t122186 = true := by
  dsimp only [t122186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160501_ok,t160502_ok,t160503_ok,t160504_ok]
  decide +kernel
def t122185 : CertTree := (.branch false t160497 [(2,t160498),(3,t160499),(8,t160500)])
theorem t122185_ok : checkTreeNode 12 85 12 [1,3,0,0,2,7,10,8,0,6,5] [] [] t122185 = true := by
  dsimp only [t122185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160497_ok,t160498_ok,t160499_ok,t160500_ok]
  decide +kernel
def t122184 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t122184_ok : checkTreeNode 12 85 12 [1,3,0,0,2,8,11,7,6,9,5] [] [] t122184 = true := by
  decide +kernel
def t122183 : CertTree := (.conflictDup 3 5 7 9)
theorem t122183_ok : checkTreeNode 12 85 12 [1,3,0,11,2,8,0,7,6,9,5] [] [] t122183 = true := by
  decide +kernel
def t122182 : CertTree := (.conflictDup 1 3 9 11)
theorem t122182_ok : checkTreeNode 12 85 12 [1,3,11,0,2,8,0,7,6,9,5] [] [] t122182 = true := by
  decide +kernel
def t122181 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122181_ok : checkTreeNode 12 85 12 [1,3,0,0,2,8,0,7,6,9,5] [11] [] t122181 = true := by
  decide +kernel
def t122180 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t122180_ok : checkTreeNode 12 85 12 [1,3,0,0,2,7,11,10,6,8,5] [] [] t122180 = true := by
  decide +kernel
def t122179 : CertTree := (.conflictDup 3 5 9 11)
theorem t122179_ok : checkTreeNode 12 85 12 [1,3,0,11,2,7,0,10,6,8,5] [] [] t122179 = true := by
  decide +kernel
def t122178 : CertTree := (.conflictDup 1 3 8 10)
theorem t122178_ok : checkTreeNode 12 85 12 [1,3,11,0,2,7,0,10,6,8,5] [] [] t122178 = true := by
  decide +kernel
def t122177 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122177_ok : checkTreeNode 12 85 12 [1,3,0,0,2,7,0,10,6,8,5] [11] [] t122177 = true := by
  decide +kernel
def t85212 : CertTree := (.dual 11 [(1,p 0x44831468a41852082902),(1,p 0x3463142908),(1,p 0x1a318a)] [])
theorem t85212_ok : checkTreeNode 12 85 11 [1,3,9,0,2,0,8,7,10,6,5] [] [] t85212 = true := by
  decide +kernel
def t85211 : CertTree := (.conflictDup 1 3 4 6)
theorem t85211_ok : checkTreeNode 12 85 11 [1,3,9,0,2,10,8,7,0,6,5] [] [] t85211 = true := by
  decide +kernel
def t85210 : CertTree := (.conflictDup 1 3 3 5)
theorem t85210_ok : checkTreeNode 12 85 11 [1,3,9,10,2,0,8,7,0,6,5] [] [] t85210 = true := by
  decide +kernel
def t85209 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t85209_ok : checkTreeNode 12 85 11 [1,3,9,0,2,0,8,7,0,6,5] [10] [] t85209 = true := by
  decide +kernel
def t85208 : CertTree := (.advance 9 11 t122189)
theorem t85208_ok : checkTreeNode 12 85 11 [1,3,0,0,2,8,0,7,9,6,5] [] [] t85208 = true := by
  dsimp only [t85208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122189_ok]
  decide +kernel
def t85207 : CertTree := (.advance 9 11 t122188)
theorem t85207_ok : checkTreeNode 12 85 11 [1,3,0,0,2,8,9,7,0,6,5] [] [] t85207 = true := by
  dsimp only [t85207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122188_ok]
  decide +kernel
def t85206 : CertTree := (.dual 16 [(1,p 0x3c731458a41852082902),(4,p 0x3c63142908)] [])
theorem t85206_ok : checkTreeNode 12 85 11 [1,3,9,0,2,0,7,10,8,6,5] [] [] t85206 = true := by
  decide +kernel
def t85205 : CertTree := (.conflictDup 4 7 8 11)
theorem t85205_ok : checkTreeNode 12 85 11 [1,3,9,0,2,10,7,0,8,6,5] [] [] t85205 = true := by
  decide +kernel
def t85204 : CertTree := (.conflictDup 2 4 8 11)
theorem t85204_ok : checkTreeNode 12 85 11 [1,3,9,10,2,0,7,0,8,6,5] [] [] t85204 = true := by
  decide +kernel
def t85203 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85203_ok : checkTreeNode 12 85 11 [1,3,9,0,2,0,7,0,8,6,5] [10] [] t85203 = true := by
  decide +kernel
def t85202 : CertTree := (.dual 11 [(1,p 0x44831468a41852082902),(1,p 0x3463142908),(1,p 0x1a318a)] [])
theorem t85202_ok : checkTreeNode 12 85 11 [1,3,9,0,2,0,7,8,10,6,5] [] [] t85202 = true := by
  decide +kernel
def t85201 : CertTree := (.conflictDup 1 3 4 6)
theorem t85201_ok : checkTreeNode 12 85 11 [1,3,9,0,2,10,7,8,0,6,5] [] [] t85201 = true := by
  decide +kernel
def t85200 : CertTree := (.conflictDup 1 3 3 5)
theorem t85200_ok : checkTreeNode 12 85 11 [1,3,9,10,2,0,7,8,0,6,5] [] [] t85200 = true := by
  decide +kernel
def t85199 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t85199_ok : checkTreeNode 12 85 11 [1,3,9,0,2,0,7,8,0,6,5] [10] [] t85199 = true := by
  decide +kernel
def t85198 : CertTree := (.advance 9 11 t122187)
theorem t85198_ok : checkTreeNode 12 85 11 [1,3,0,0,2,7,0,10,8,6,5] [] [] t85198 = true := by
  dsimp only [t85198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122187_ok]
  decide +kernel
def t85197 : CertTree := (.conflictDup 4 7 8 11)
theorem t85197_ok : checkTreeNode 12 85 11 [1,3,0,0,2,7,10,0,8,6,5] [] [] t85197 = true := by
  decide +kernel
def t85196 : CertTree := (.conflictDup 3 6 8 11)
theorem t85196_ok : checkTreeNode 12 85 11 [1,3,0,10,2,7,0,0,8,6,5] [] [] t85196 = true := by
  decide +kernel
def t85195 : CertTree := (.conflictDup 0 3 8 10)
theorem t85195_ok : checkTreeNode 12 85 11 [1,3,10,0,2,7,0,0,8,6,5] [] [] t85195 = true := by
  decide +kernel
def t85194 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t85194_ok : checkTreeNode 12 85 11 [1,3,0,0,2,7,0,0,8,6,5] [10] [] t85194 = true := by
  decide +kernel
def t85193 : CertTree := (.advance 9 11 t122186)
theorem t85193_ok : checkTreeNode 12 85 11 [1,3,0,0,2,7,0,8,10,6,5] [] [] t85193 = true := by
  dsimp only [t85193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122186_ok]
  decide +kernel
def t85192 : CertTree := (.advance 9 11 t122185)
theorem t85192_ok : checkTreeNode 12 85 11 [1,3,0,0,2,7,10,8,0,6,5] [] [] t85192 = true := by
  dsimp only [t85192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122185_ok]
  decide +kernel
def t85191 : CertTree := (.dual 9997 [(833,p 0x5cb4a0992730939441c834618830c2),(2500,p 0x4a52)] [])
theorem t85191_ok : checkTreeNode 12 85 11 [1,3,0,10,2,7,0,8,0,6,5] [] [] t85191 = true := by
  decide +kernel
def t85190 : CertTree := (.dual 2 [(1,p 0x12948739c2908),(1,p 0x94a439ce)] [])
theorem t85190_ok : checkTreeNode 12 85 11 [1,3,10,0,2,7,0,8,0,6,5] [] [] t85190 = true := by
  decide +kernel
def t85189 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t85189_ok : checkTreeNode 12 85 11 [1,3,0,0,2,7,0,8,0,6,5] [10] [] t85189 = true := by
  decide +kernel
def t85188 : CertTree := (.conflictDup 6 8 8 11)
theorem t85188_ok : checkTreeNode 12 85 11 [1,3,0,0,2,9,10,8,6,7,5] [] [] t85188 = true := by
  decide +kernel
def t85187 : CertTree := (.conflictDup 3 5 9 11)
theorem t85187_ok : checkTreeNode 12 85 11 [1,3,0,10,2,9,0,8,6,7,5] [] [] t85187 = true := by
  decide +kernel
def t85186 : CertTree := (.conflictDup 1 3 8 10)
theorem t85186_ok : checkTreeNode 12 85 11 [1,3,10,0,2,9,0,8,6,7,5] [] [] t85186 = true := by
  decide +kernel
def t85185 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t85185_ok : checkTreeNode 12 85 11 [1,3,0,0,2,9,0,8,6,7,5] [10] [] t85185 = true := by
  decide +kernel
def t85184 : CertTree := (.conflictDup 6 8 8 11)
theorem t85184_ok : checkTreeNode 12 85 11 [1,3,0,9,2,0,8,10,6,7,5] [] [] t85184 = true := by
  decide +kernel
def t85183 : CertTree := (.conflictDup 4 6 9 11)
theorem t85183_ok : checkTreeNode 12 85 11 [1,3,0,9,2,10,8,0,6,7,5] [] [] t85183 = true := by
  decide +kernel
def t85182 : CertTree := (.conflictDup 1 3 8 10)
theorem t85182_ok : checkTreeNode 12 85 11 [1,3,10,9,2,0,8,0,6,7,5] [] [] t85182 = true := by
  decide +kernel
def t85181 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t85181_ok : checkTreeNode 12 85 11 [1,3,0,9,2,0,8,0,6,7,5] [10] [] t85181 = true := by
  decide +kernel
def t85180 : CertTree := (.branch false t122181 [(2,t122182),(3,t122183),(6,t122184)])
theorem t85180_ok : checkTreeNode 12 85 11 [1,3,0,0,2,8,0,7,6,9,5] [] [] t85180 = true := by
  dsimp only [t85180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122181_ok,t122182_ok,t122183_ok,t122184_ok]
  decide +kernel
def t85179 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t85179_ok : checkTreeNode 12 85 11 [1,3,0,9,2,0,7,10,6,8,5] [] [] t85179 = true := by
  decide +kernel
def t85178 : CertTree := (.conflictDup 4 7 8 11)
theorem t85178_ok : checkTreeNode 12 85 11 [1,3,0,9,2,10,7,0,6,8,5] [] [] t85178 = true := by
  decide +kernel
def t85177 : CertTree := (.conflictDup 1 3 9 11)
theorem t85177_ok : checkTreeNode 12 85 11 [1,3,10,9,2,0,7,0,6,8,5] [] [] t85177 = true := by
  decide +kernel
def t85176 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t85176_ok : checkTreeNode 12 85 11 [1,3,0,9,2,0,7,0,6,8,5] [10] [] t85176 = true := by
  decide +kernel
def t85175 : CertTree := (.dual 16 [(1,p 0x3c731458a41852082902),(4,p 0x3c63142908)] [])
theorem t85175_ok : checkTreeNode 12 85 11 [1,3,8,0,2,0,7,10,6,9,5] [] [] t85175 = true := by
  decide +kernel
def t85174 : CertTree := (.conflictDup 0 3 4 6)
theorem t85174_ok : checkTreeNode 12 85 11 [1,3,8,0,2,10,7,0,6,9,5] [] [] t85174 = true := by
  decide +kernel
def t85173 : CertTree := (.conflictDup 2 5 8 11)
theorem t85173_ok : checkTreeNode 12 85 11 [1,3,8,10,2,0,7,0,6,9,5] [] [] t85173 = true := by
  decide +kernel
def t85172 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85172_ok : checkTreeNode 12 85 11 [1,3,8,0,2,0,7,0,6,9,5] [10] [] t85172 = true := by
  decide +kernel
def t85171 : CertTree := (.branch false t122177 [(2,t122178),(3,t122179),(6,t122180)])
theorem t85171_ok : checkTreeNode 12 85 11 [1,3,0,0,2,7,0,10,6,8,5] [] [] t85171 = true := by
  dsimp only [t85171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122177_ok,t122178_ok,t122179_ok,t122180_ok]
  decide +kernel
def t85170 : CertTree := (.conflictDup 4 7 8 11)
theorem t85170_ok : checkTreeNode 12 85 11 [1,3,0,0,2,7,10,0,6,8,5] [] [] t85170 = true := by
  decide +kernel
def t85169 : CertTree := (.conflictDup 3 6 8 11)
theorem t85169_ok : checkTreeNode 12 85 11 [1,3,0,10,2,7,0,0,6,8,5] [] [] t85169 = true := by
  decide +kernel
def t85168 : CertTree := (.conflictDup 1 3 9 11)
theorem t85168_ok : checkTreeNode 12 85 11 [1,3,10,0,2,7,0,0,6,8,5] [] [] t85168 = true := by
  decide +kernel
def t85167 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t85167_ok : checkTreeNode 12 85 11 [1,3,0,0,2,7,0,0,6,8,5] [10] [] t85167 = true := by
  decide +kernel
def t49299 : CertTree := (.dual 33 [(2,p 0x990628f2c518828c2),(1,p 0x890628d2c518828c2),(2,p 0x78e628b1c318818c2)] [])
theorem t49299_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,9,8,7,6,5] [] [] t49299 = true := by
  decide +kernel
def t49298 : CertTree := (.conflictDup 4 6 9 11)
theorem t49298_ok : checkTreeNode 12 85 10 [1,3,0,0,2,9,0,8,7,6,5] [] [] t49298 = true := by
  decide +kernel
def t49297 : CertTree := (.conflictDup 3 5 9 11)
theorem t49297_ok : checkTreeNode 12 85 10 [1,3,0,9,2,0,0,8,7,6,5] [] [] t49297 = true := by
  decide +kernel
def t49296 : CertTree := (.conflictDup 0 3 8 10)
theorem t49296_ok : checkTreeNode 12 85 10 [1,3,9,0,2,0,0,8,7,6,5] [] [] t49296 = true := by
  decide +kernel
def t49295 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t49295_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,0,8,7,6,5] [9] [] t49295 = true := by
  decide +kernel
def t49294 : CertTree := (.dual 33 [(2,p 0x990628f2c518828c2),(1,p 0x890628d2c518828c2),(2,p 0x78e628b1c318818c2)] [])
theorem t49294_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,8,9,7,6,5] [] [] t49294 = true := by
  decide +kernel
def t49293 : CertTree := (.conflictDup 4 6 9 11)
theorem t49293_ok : checkTreeNode 12 85 10 [1,3,0,0,2,9,8,0,7,6,5] [] [] t49293 = true := by
  decide +kernel
def t49292 : CertTree := (.conflictDup 3 5 9 11)
theorem t49292_ok : checkTreeNode 12 85 10 [1,3,0,9,2,0,8,0,7,6,5] [] [] t49292 = true := by
  decide +kernel
def t49291 : CertTree := (.conflictDup 0 3 8 10)
theorem t49291_ok : checkTreeNode 12 85 10 [1,3,9,0,2,0,8,0,7,6,5] [] [] t49291 = true := by
  decide +kernel
def t49290 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t49290_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,8,0,7,6,5] [9] [] t49290 = true := by
  decide +kernel
def t49289 : CertTree := (.dual 10 [(2,p 0x111ce60e728d1c318818c2),(1,p 0xe738b1c318818c2),(1,p 0x1ce71618c6)] [])
theorem t49289_ok : checkTreeNode 12 85 10 [1,3,0,0,2,8,0,9,7,6,5] [] [] t49289 = true := by
  decide +kernel
def t49288 : CertTree := (.dual 9 [(1,p 0xa92838d1c318818c2),(2,p 0x12840d1c318818c2)] [])
theorem t49288_ok : checkTreeNode 12 85 10 [1,3,0,0,2,8,9,0,7,6,5] [] [] t49288 = true := by
  decide +kernel
def t49287 : CertTree := (.conflictDup 3 5 9 11)
theorem t49287_ok : checkTreeNode 12 85 10 [1,3,0,9,2,8,0,0,7,6,5] [] [] t49287 = true := by
  decide +kernel
def t49286 : CertTree := (.conflictDup 0 3 8 10)
theorem t49286_ok : checkTreeNode 12 85 10 [1,3,9,0,2,8,0,0,7,6,5] [] [] t49286 = true := by
  decide +kernel
def t49285 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t49285_ok : checkTreeNode 12 85 10 [1,3,0,0,2,8,0,0,7,6,5] [9] [] t49285 = true := by
  decide +kernel
def t49284 : CertTree := (.dual 33 [(2,p 0x990628f2c518828c2),(1,p 0x890628d2c518828c2),(2,p 0x78e628b1c318818c2)] [])
theorem t49284_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,9,7,8,6,5] [] [] t49284 = true := by
  decide +kernel
def t49283 : CertTree := (.conflictDup 4 6 9 11)
theorem t49283_ok : checkTreeNode 12 85 10 [1,3,0,0,2,9,0,7,8,6,5] [] [] t49283 = true := by
  decide +kernel
def t49282 : CertTree := (.conflictDup 3 5 9 11)
theorem t49282_ok : checkTreeNode 12 85 10 [1,3,0,9,2,0,0,7,8,6,5] [] [] t49282 = true := by
  decide +kernel
def t49281 : CertTree := (.dual 20 [(1,p 0x153c731458a41852082902),(4,p 0x113c63142908),(2,p 0xf3463142908)] [])
theorem t49281_ok : checkTreeNode 12 85 10 [1,3,9,0,2,0,0,7,8,6,5] [] [] t49281 = true := by
  decide +kernel
def t49280 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t49280_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,0,7,8,6,5] [9] [] t49280 = true := by
  decide +kernel
def t49279 : CertTree := (.conflictDup 6 8 8 10)
theorem t49279_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,8,7,9,6,5] [] [] t49279 = true := by
  decide +kernel
def t49278 : CertTree := (.conflictDup 4 6 9 11)
theorem t49278_ok : checkTreeNode 12 85 10 [1,3,0,0,2,9,8,7,0,6,5] [] [] t49278 = true := by
  decide +kernel
def t49277 : CertTree := (.conflictDup 3 5 9 11)
theorem t49277_ok : checkTreeNode 12 85 10 [1,3,0,9,2,0,8,7,0,6,5] [] [] t49277 = true := by
  decide +kernel
def t49276 : CertTree := (.branch false t85209 [(3,t85210),(5,t85211),(8,t85212)])
theorem t49276_ok : checkTreeNode 12 85 10 [1,3,9,0,2,0,8,7,0,6,5] [] [] t49276 = true := by
  dsimp only [t49276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85209_ok,t85210_ok,t85211_ok,t85212_ok]
  decide +kernel
def t49275 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t49275_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,8,7,0,6,5] [9] [] t49275 = true := by
  decide +kernel
def t49274 : CertTree := (.advance 4 6 t85208)
theorem t49274_ok : checkTreeNode 12 85 10 [1,3,0,0,2,8,0,7,9,6,5] [] [] t49274 = true := by
  dsimp only [t49274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85208_ok]
  decide +kernel
def t49273 : CertTree := (.advance 4 6 t85207)
theorem t49273_ok : checkTreeNode 12 85 10 [1,3,0,0,2,8,9,7,0,6,5] [] [] t49273 = true := by
  dsimp only [t49273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85207_ok]
  decide +kernel
def t49272 : CertTree := (.conflictDup 3 5 9 11)
theorem t49272_ok : checkTreeNode 12 85 10 [1,3,0,9,2,8,0,7,0,6,5] [] [] t49272 = true := by
  decide +kernel
def t49271 : CertTree := (.dual 10 [(1,p 0x5cb4a0a90730839468c41852082902),(2,p 0x94a439ce)] [])
theorem t49271_ok : checkTreeNode 12 85 10 [1,3,9,0,2,8,0,7,0,6,5] [] [] t49271 = true := by
  decide +kernel
def t49270 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t49270_ok : checkTreeNode 12 85 10 [1,3,0,0,2,8,0,7,0,6,5] [9] [] t49270 = true := by
  decide +kernel
def t49269 : CertTree := (.dual 33 [(2,p 0x990628f2c518828c2),(1,p 0x890628d2c518828c2),(2,p 0x78e628b1c318818c2)] [])
theorem t49269_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,7,9,8,6,5] [] [] t49269 = true := by
  decide +kernel
def t49268 : CertTree := (.conflictDup 4 6 9 11)
theorem t49268_ok : checkTreeNode 12 85 10 [1,3,0,0,2,9,7,0,8,6,5] [] [] t49268 = true := by
  decide +kernel
def t49267 : CertTree := (.conflictDup 3 5 9 11)
theorem t49267_ok : checkTreeNode 12 85 10 [1,3,0,9,2,0,7,0,8,6,5] [] [] t49267 = true := by
  decide +kernel
def t49266 : CertTree := (.branch false t85203 [(3,t85204),(5,t85205),(7,t85206)])
theorem t49266_ok : checkTreeNode 12 85 10 [1,3,9,0,2,0,7,0,8,6,5] [] [] t49266 = true := by
  dsimp only [t49266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85203_ok,t85204_ok,t85205_ok,t85206_ok]
  decide +kernel
def t49265 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t49265_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,7,0,8,6,5] [9] [] t49265 = true := by
  decide +kernel
def t49264 : CertTree := (.conflictDup 6 8 8 10)
theorem t49264_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,7,8,9,6,5] [] [] t49264 = true := by
  decide +kernel
def t49263 : CertTree := (.conflictDup 4 6 9 11)
theorem t49263_ok : checkTreeNode 12 85 10 [1,3,0,0,2,9,7,8,0,6,5] [] [] t49263 = true := by
  decide +kernel
def t49262 : CertTree := (.conflictDup 3 5 9 11)
theorem t49262_ok : checkTreeNode 12 85 10 [1,3,0,9,2,0,7,8,0,6,5] [] [] t49262 = true := by
  decide +kernel
def t49261 : CertTree := (.branch false t85199 [(3,t85200),(5,t85201),(8,t85202)])
theorem t49261_ok : checkTreeNode 12 85 10 [1,3,9,0,2,0,7,8,0,6,5] [] [] t49261 = true := by
  dsimp only [t49261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85199_ok,t85200_ok,t85201_ok,t85202_ok]
  decide +kernel
def t49260 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t49260_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,7,8,0,6,5] [9] [] t49260 = true := by
  decide +kernel
def t49259 : CertTree := (.branch false t85194 [(2,t85195),(3,t85196),(6,t85197),(7,t85198)])
theorem t49259_ok : checkTreeNode 12 85 10 [1,3,0,0,2,7,0,0,8,6,5] [] [] t49259 = true := by
  dsimp only [t49259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85194_ok,t85195_ok,t85196_ok,t85197_ok,t85198_ok]
  decide +kernel
def t49258 : CertTree := (.branch false t85189 [(2,t85190),(3,t85191),(6,t85192),(8,t85193)])
theorem t49258_ok : checkTreeNode 12 85 10 [1,3,0,0,2,7,0,8,0,6,5] [] [] t49258 = true := by
  dsimp only [t49258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85189_ok,t85190_ok,t85191_ok,t85192_ok,t85193_ok]
  decide +kernel
def t49257 : CertTree := (.dual 10000 [(476,p 0x992628f2c518828c2),(476,p 0x890628d2c518828c2),(477,p 0x78e628b1c318818c2)] [])
theorem t49257_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,9,8,6,7,5] [] [] t49257 = true := by
  decide +kernel
def t49256 : CertTree := (.branch false t85185 [(2,t85186),(3,t85187),(6,t85188)])
theorem t49256_ok : checkTreeNode 12 85 10 [1,3,0,0,2,9,0,8,6,7,5] [] [] t49256 = true := by
  dsimp only [t49256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85185_ok,t85186_ok,t85187_ok,t85188_ok]
  decide +kernel
def t49255 : CertTree := (.dual 10000 [(741,p 0x1544831439882c518828c2),(370,p 0x1344831431882c518828c2),(741,p 0x79a318a)] [])
theorem t49255_ok : checkTreeNode 12 85 10 [1,3,0,9,2,0,0,8,6,7,5] [] [] t49255 = true := by
  decide +kernel
def t49254 : CertTree := (.conflictDup 1 3 9 11)
theorem t49254_ok : checkTreeNode 12 85 10 [1,3,9,0,2,0,0,8,6,7,5] [] [] t49254 = true := by
  decide +kernel
def t49253 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t49253_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,0,8,6,7,5] [9] [] t49253 = true := by
  decide +kernel
def t49252 : CertTree := (.dual 10000 [(476,p 0x992628f2c518828c2),(476,p 0x890628d2c518828c2),(477,p 0x78e628b1c318818c2)] [])
theorem t49252_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,8,9,6,7,5] [] [] t49252 = true := by
  decide +kernel
def t49251 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t49251_ok : checkTreeNode 12 85 10 [1,3,0,0,2,9,8,0,6,7,5] [] [] t49251 = true := by
  decide +kernel
def t49250 : CertTree := (.branch false t85181 [(2,t85182),(5,t85183),(7,t85184)])
theorem t49250_ok : checkTreeNode 12 85 10 [1,3,0,9,2,0,8,0,6,7,5] [] [] t49250 = true := by
  dsimp only [t49250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85181_ok,t85182_ok,t85183_ok,t85184_ok]
  decide +kernel
def t49249 : CertTree := (.conflictDup 1 3 9 11)
theorem t49249_ok : checkTreeNode 12 85 10 [1,3,9,0,2,0,8,0,6,7,5] [] [] t49249 = true := by
  decide +kernel
def t49248 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t49248_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,8,0,6,7,5] [9] [] t49248 = true := by
  decide +kernel
def t49247 : CertTree := (.dual 10 [(2,p 0x111ce60e728d1c318818c2),(1,p 0xe738b1c318818c2),(1,p 0x1ce71618c6)] [])
theorem t49247_ok : checkTreeNode 12 85 10 [1,3,0,0,2,8,0,9,6,7,5] [] [] t49247 = true := by
  decide +kernel
def t49246 : CertTree := (.dual 9 [(1,p 0xa92838d1c318818c2),(2,p 0x12840d1c318818c2)] [])
theorem t49246_ok : checkTreeNode 12 85 10 [1,3,0,0,2,8,9,0,6,7,5] [] [] t49246 = true := by
  decide +kernel
def t49245 : CertTree := (.dual 10000 [(3333,p 0x2239ce1c318818c2),(6667,p 0x2239ce)] [])
theorem t49245_ok : checkTreeNode 12 85 10 [1,3,0,9,2,8,0,0,6,7,5] [] [] t49245 = true := by
  decide +kernel
def t49244 : CertTree := (.conflictDup 1 3 9 11)
theorem t49244_ok : checkTreeNode 12 85 10 [1,3,9,0,2,8,0,0,6,7,5] [] [] t49244 = true := by
  decide +kernel
def t49243 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t49243_ok : checkTreeNode 12 85 10 [1,3,0,0,2,8,0,0,6,7,5] [9] [] t49243 = true := by
  decide +kernel
def t49242 : CertTree := (.advance 4 6 t85180)
theorem t49242_ok : checkTreeNode 12 85 10 [1,3,0,0,2,8,0,7,6,9,5] [] [] t49242 = true := by
  dsimp only [t49242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85180_ok]
  decide +kernel
def t49241 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t49241_ok : checkTreeNode 12 85 10 [1,3,0,0,2,8,9,7,6,0,5] [] [] t49241 = true := by
  decide +kernel
def t49240 : CertTree := (.dual 9997 [(333,p 0xb96a48b520b94730939449c834618830c2),(500,p 0xb96a48b520992730739439c834518828c2),(1000,p 0xb96a48739c18c6)] [])
theorem t49240_ok : checkTreeNode 12 85 10 [1,3,0,9,2,8,0,7,6,0,5] [] [] t49240 = true := by
  decide +kernel
def t49239 : CertTree := (.conflictDup 0 3 7 9)
theorem t49239_ok : checkTreeNode 12 85 10 [1,3,9,0,2,8,0,7,6,0,5] [] [] t49239 = true := by
  decide +kernel
def t49238 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t49238_ok : checkTreeNode 12 85 10 [1,3,0,0,2,8,0,7,6,0,5] [9] [] t49238 = true := by
  decide +kernel
def t49237 : CertTree := (.dual 10000 [(476,p 0x992628f2c518828c2),(476,p 0x890628d2c518828c2),(477,p 0x78e628b1c318818c2)] [])
theorem t49237_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,7,9,6,8,5] [] [] t49237 = true := by
  decide +kernel
def t49236 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t49236_ok : checkTreeNode 12 85 10 [1,3,0,0,2,9,7,0,6,8,5] [] [] t49236 = true := by
  decide +kernel
def t49235 : CertTree := (.branch false t85176 [(2,t85177),(5,t85178),(7,t85179)])
theorem t49235_ok : checkTreeNode 12 85 10 [1,3,0,9,2,0,7,0,6,8,5] [] [] t49235 = true := by
  dsimp only [t49235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85176_ok,t85177_ok,t85178_ok,t85179_ok]
  decide +kernel
def t49234 : CertTree := (.conflictDup 0 3 9 11)
theorem t49234_ok : checkTreeNode 12 85 10 [1,3,9,0,2,0,7,0,6,8,5] [] [] t49234 = true := by
  decide +kernel
def t49233 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t49233_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,7,0,6,8,5] [9] [] t49233 = true := by
  decide +kernel
def t49232 : CertTree := (.branch false t85172 [(3,t85173),(5,t85174),(7,t85175)])
theorem t49232_ok : checkTreeNode 12 85 10 [1,3,8,0,2,0,7,0,6,9,5] [] [] t49232 = true := by
  dsimp only [t49232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85172_ok,t85173_ok,t85174_ok,t85175_ok]
  decide +kernel
def t49231 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831468a41852082902),(1,p 0xa528318c)] [])
theorem t49231_ok : checkTreeNode 12 85 10 [1,3,8,0,2,0,7,9,6,0,5] [] [] t49231 = true := by
  decide +kernel
def t49230 : CertTree := (.conflictDup 1 3 4 6)
theorem t49230_ok : checkTreeNode 12 85 10 [1,3,8,0,2,9,7,0,6,0,5] [] [] t49230 = true := by
  decide +kernel
def t49229 : CertTree := (.conflictDup 1 3 3 5)
theorem t49229_ok : checkTreeNode 12 85 10 [1,3,8,9,2,0,7,0,6,0,5] [] [] t49229 = true := by
  decide +kernel
def t49228 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t49228_ok : checkTreeNode 12 85 10 [1,3,8,0,2,0,7,0,6,0,5] [9] [] t49228 = true := by
  decide +kernel
def t49227 : CertTree := (.branch false t85167 [(2,t85168),(3,t85169),(6,t85170),(7,t85171)])
theorem t49227_ok : checkTreeNode 12 85 10 [1,3,0,0,2,7,0,0,6,8,5] [] [] t49227 = true := by
  dsimp only [t49227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85167_ok,t85168_ok,t85169_ok,t85170_ok,t85171_ok]
  decide +kernel
def t25397 : CertTree := (.branch false t49295 [(2,t49296),(3,t49297),(5,t49298),(6,t49299)])
theorem t25397_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,0,8,7,6,5] [] [] t25397 = true := by
  dsimp only [t25397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49295_ok,t49296_ok,t49297_ok,t49298_ok,t49299_ok]
  decide +kernel
def t25396 : CertTree := (.branch false t49290 [(2,t49291),(3,t49292),(5,t49293),(7,t49294)])
theorem t25396_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,8,0,7,6,5] [] [] t25396 = true := by
  dsimp only [t25396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49290_ok,t49291_ok,t49292_ok,t49293_ok,t49294_ok]
  decide +kernel
def t25395 : CertTree := (.branch false t49285 [(2,t49286),(3,t49287),(6,t49288),(7,t49289)])
theorem t25395_ok : checkTreeNode 12 85 9 [1,3,0,0,2,8,0,0,7,6,5] [] [] t25395 = true := by
  dsimp only [t25395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49285_ok,t49286_ok,t49287_ok,t49288_ok,t49289_ok]
  decide +kernel
def t25394 : CertTree := (.dual 10000 [(741,p 0x5d544831439882c518828c2),(370,p 0x5d344731439882c518828c2),(741,p 0x2279a318a)] [])
theorem t25394_ok : checkTreeNode 12 85 9 [1,3,0,8,2,0,0,0,7,6,5] [] [] t25394 = true := by
  decide +kernel
def t25393 : CertTree := (.conflictDup 1 3 9 11)
theorem t25393_ok : checkTreeNode 12 85 9 [1,3,8,0,2,0,0,0,7,6,5] [] [] t25393 = true := by
  decide +kernel
def t25392 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t25392_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,0,0,7,6,5] [8] [] t25392 = true := by
  decide +kernel
def t25391 : CertTree := (.branch false t49280 [(2,t49281),(3,t49282),(5,t49283),(6,t49284)])
theorem t25391_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,0,7,8,6,5] [] [] t25391 = true := by
  dsimp only [t25391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49280_ok,t49281_ok,t49282_ok,t49283_ok,t49284_ok]
  decide +kernel
def t25390 : CertTree := (.branch false t49275 [(2,t49276),(3,t49277),(5,t49278),(8,t49279)])
theorem t25390_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,8,7,0,6,5] [] [] t25390 = true := by
  dsimp only [t25390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49275_ok,t49276_ok,t49277_ok,t49278_ok,t49279_ok]
  decide +kernel
def t25389 : CertTree := (.branch false t49270 [(2,t49271),(3,t49272),(6,t49273),(8,t49274)])
theorem t25389_ok : checkTreeNode 12 85 9 [1,3,0,0,2,8,0,7,0,6,5] [] [] t25389 = true := by
  dsimp only [t25389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49270_ok,t49271_ok,t49272_ok,t49273_ok,t49274_ok]
  decide +kernel
def t25388 : CertTree := (.dual 9 [(1,p 0xb96941544831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t25388_ok : checkTreeNode 12 85 9 [1,3,0,8,2,0,0,7,0,6,5] [] [] t25388 = true := by
  decide +kernel
def t25387 : CertTree := (.conflictDup 1 3 9 11)
theorem t25387_ok : checkTreeNode 12 85 9 [1,3,8,0,2,0,0,7,0,6,5] [] [] t25387 = true := by
  decide +kernel
def t25386 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t25386_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,0,7,0,6,5] [8] [] t25386 = true := by
  decide +kernel
def t25385 : CertTree := (.branch false t49265 [(2,t49266),(3,t49267),(5,t49268),(7,t49269)])
theorem t25385_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,7,0,8,6,5] [] [] t25385 = true := by
  dsimp only [t25385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49265_ok,t49266_ok,t49267_ok,t49268_ok,t49269_ok]
  decide +kernel
def t25384 : CertTree := (.branch false t49260 [(2,t49261),(3,t49262),(5,t49263),(8,t49264)])
theorem t25384_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,7,8,0,6,5] [] [] t25384 = true := by
  dsimp only [t25384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49260_ok,t49261_ok,t49262_ok,t49263_ok,t49264_ok]
  decide +kernel
def t25383 : CertTree := (.dual 25 [(1,p 0xbae5a0e29061482913c618830c2),(2,p 0x2e990838d1c318818c2),(2,p 0x2a890838b1c318818c2)] [])
theorem t25383_ok : checkTreeNode 12 85 9 [1,3,0,0,2,8,7,0,0,6,5] [] [] t25383 = true := by
  decide +kernel
def t25382 : CertTree := (.dual 9 [(1,p 0xbae520e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t25382_ok : checkTreeNode 12 85 9 [1,3,0,8,2,0,7,0,0,6,5] [] [] t25382 = true := by
  decide +kernel
def t25381 : CertTree := (.conflictDup 1 3 9 11)
theorem t25381_ok : checkTreeNode 12 85 9 [1,3,8,0,2,0,7,0,0,6,5] [] [] t25381 = true := by
  decide +kernel
def t25380 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t25380_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,7,0,0,6,5] [8] [] t25380 = true := by
  decide +kernel
def t25379 : CertTree := (.advance 4 6 t49259)
theorem t25379_ok : checkTreeNode 12 85 9 [1,3,0,0,2,7,0,0,8,6,5] [] [] t25379 = true := by
  dsimp only [t25379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49259_ok]
  decide +kernel
def t25378 : CertTree := (.advance 4 6 t49258)
theorem t25378_ok : checkTreeNode 12 85 9 [1,3,0,0,2,7,0,8,0,6,5] [] [] t25378 = true := by
  dsimp only [t25378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49258_ok]
  decide +kernel
def t25377 : CertTree := (.dual 25 [(1,p 0xbae5a0e29061482913c618830c2),(2,p 0x2e990838d1c318818c2),(2,p 0x2a890838b1c318818c2)] [])
theorem t25377_ok : checkTreeNode 12 85 9 [1,3,0,0,2,7,8,0,0,6,5] [] [] t25377 = true := by
  decide +kernel
def t25376 : CertTree := (.dual 10 [(1,p 0xbae990730739439c834518828c2),(3,p 0x9a239ce)] [])
theorem t25376_ok : checkTreeNode 12 85 9 [1,3,0,8,2,7,0,0,0,6,5] [] [] t25376 = true := by
  decide +kernel
def t25375 : CertTree := (.conflictDup 1 3 9 11)
theorem t25375_ok : checkTreeNode 12 85 9 [1,3,8,0,2,7,0,0,0,6,5] [] [] t25375 = true := by
  decide +kernel
def t25374 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t25374_ok : checkTreeNode 12 85 9 [1,3,0,0,2,7,0,0,0,6,5] [8] [] t25374 = true := by
  decide +kernel
def t25373 : CertTree := (.branch false t49253 [(2,t49254),(3,t49255),(5,t49256),(6,t49257)])
theorem t25373_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,0,8,6,7,5] [] [] t25373 = true := by
  dsimp only [t25373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49253_ok,t49254_ok,t49255_ok,t49256_ok,t49257_ok]
  decide +kernel
def t25372 : CertTree := (.branch false t49248 [(2,t49249),(3,t49250),(5,t49251),(7,t49252)])
theorem t25372_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,8,0,6,7,5] [] [] t25372 = true := by
  dsimp only [t25372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49248_ok,t49249_ok,t49250_ok,t49251_ok,t49252_ok]
  decide +kernel
def t25371 : CertTree := (.branch false t49243 [(2,t49244),(3,t49245),(6,t49246),(7,t49247)])
theorem t25371_ok : checkTreeNode 12 85 9 [1,3,0,0,2,8,0,0,6,7,5] [] [] t25371 = true := by
  dsimp only [t25371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49243_ok,t49244_ok,t49245_ok,t49246_ok,t49247_ok]
  decide +kernel
def t25370 : CertTree := (.dual 10000 [(741,p 0x5d544831439882c518828c2),(370,p 0x5d344731439882c518828c2),(741,p 0x2279a318a)] [])
theorem t25370_ok : checkTreeNode 12 85 9 [1,3,0,8,2,0,0,0,6,7,5] [] [] t25370 = true := by
  decide +kernel
def t25369 : CertTree := (.conflictDup 0 3 9 11)
theorem t25369_ok : checkTreeNode 12 85 9 [1,3,8,0,2,0,0,0,6,7,5] [] [] t25369 = true := by
  decide +kernel
def t25368 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t25368_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,0,0,6,7,5] [8] [] t25368 = true := by
  decide +kernel
def t25367 : CertTree := (.conflictDup 7 9 9 11)
theorem t25367_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,0,7,6,8,5] [] [] t25367 = true := by
  decide +kernel
def t25366 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t25366_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,8,7,6,0,5] [] [] t25366 = true := by
  decide +kernel
def t25365 : CertTree := (.branch false t49238 [(2,t49239),(3,t49240),(6,t49241),(9,t49242)])
theorem t25365_ok : checkTreeNode 12 85 9 [1,3,0,0,2,8,0,7,6,0,5] [] [] t25365 = true := by
  dsimp only [t25365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49238_ok,t49239_ok,t49240_ok,t49241_ok,t49242_ok]
  decide +kernel
def t25364 : CertTree := (.dual 10003 [(526,p 0x172d4916a4174c8314418834518828c2),(527,p 0x172d4916a41344731439882c518828c2),(526,p 0xa528318c),(2105,p 0x5294)] [])
theorem t25364_ok : checkTreeNode 12 85 9 [1,3,0,8,2,0,0,7,6,0,5] [] [] t25364 = true := by
  decide +kernel
def t25363 : CertTree := (.dual 9999 [(714,p 0x172d4916a4154c831468a41852082902),(238,p 0x172d4916a41344731468a41852082902),(715,p 0xb94a4913463142108),(714,p 0x16a50f3463142108)] [])
theorem t25363_ok : checkTreeNode 12 85 9 [1,3,8,0,2,0,0,7,6,0,5] [] [] t25363 = true := by
  decide +kernel
def t25362 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t25362_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,0,7,6,0,5] [8] [] t25362 = true := by
  decide +kernel
def t25361 : CertTree := (.branch false t49233 [(2,t49234),(3,t49235),(5,t49236),(7,t49237)])
theorem t25361_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,7,0,6,8,5] [] [] t25361 = true := by
  dsimp only [t25361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49233_ok,t49234_ok,t49235_ok,t49236_ok,t49237_ok]
  decide +kernel
def t25360 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t25360_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,7,8,6,0,5] [] [] t25360 = true := by
  decide +kernel
def t25359 : CertTree := (.dual 10002 [(217,p 0x172d492e5a0e2d061682933c718838c2),(218,p 0x172d492e5a0e29061482933c618830c2),(1304,p 0x5cb524890838b1c318818c2)] [])
theorem t25359_ok : checkTreeNode 12 85 9 [1,3,0,0,2,8,7,0,6,0,5] [] [] t25359 = true := by
  decide +kernel
def t25358 : CertTree := (.dual 4999 [(345,p 0x172d492e5a0e4c8314398834518828c2),(172,p 0x172d492e4a0e44731439882c518828c2),(345,p 0xa528318c),(862,p 0x5294)] [])
theorem t25358_ok : checkTreeNode 12 85 9 [1,3,0,8,2,0,7,0,6,0,5] [] [] t25358 = true := by
  decide +kernel
def t25357 : CertTree := (.branch false t49228 [(3,t49229),(5,t49230),(7,t49231),(9,t49232)])
theorem t25357_ok : checkTreeNode 12 85 9 [1,3,8,0,2,0,7,0,6,0,5] [] [] t25357 = true := by
  dsimp only [t25357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49228_ok,t49229_ok,t49230_ok,t49231_ok,t49232_ok]
  decide +kernel
def t25356 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t25356_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,7,0,6,0,5] [8] [] t25356 = true := by
  decide +kernel
def t25355 : CertTree := (.advance 4 6 t49227)
theorem t25355_ok : checkTreeNode 12 85 9 [1,3,0,0,2,7,0,0,6,8,5] [] [] t25355 = true := by
  dsimp only [t25355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49227_ok]
  decide +kernel
def t25354 : CertTree := (.dual 10003 [(667,p 0x172d4916a41524e612728f34618830c2),(666,p 0x172d4914a4111ce60e728b1c318818c2),(2000,p 0x5294)] [])
theorem t25354_ok : checkTreeNode 12 85 9 [1,3,0,0,2,7,0,8,6,0,5] [] [] t25354 = true := by
  decide +kernel
def t25353 : CertTree := (.dual 10002 [(217,p 0x172d492e5a0e2d061682933c718838c2),(218,p 0x172d492e5a0e29061482933c618830c2),(1304,p 0x5cb524890838b1c318818c2)] [])
theorem t25353_ok : checkTreeNode 12 85 9 [1,3,0,0,2,7,8,0,6,0,5] [] [] t25353 = true := by
  decide +kernel
def t25352 : CertTree := (.dual 9998 [(833,p 0x172d492e992730839439c834618830c2),(2500,p 0x2d4a2239ce)] [])
theorem t25352_ok : checkTreeNode 12 85 9 [1,3,0,8,2,7,0,0,6,0,5] [] [] t25352 = true := by
  decide +kernel
def t25351 : CertTree := (.dual 16 [(1,p 0x172d492e992730839478c41862083102),(3,p 0x5a9444739c2108),(4,p 0x294a2239ce)] [])
theorem t25351_ok : checkTreeNode 12 85 9 [1,3,8,0,2,7,0,0,6,0,5] [] [] t25351 = true := by
  decide +kernel
def t25350 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t25350_ok : checkTreeNode 12 85 9 [1,3,0,0,2,7,0,0,6,0,5] [8] [] t25350 = true := by
  decide +kernel
def t12391 : CertTree := (.branch false t25392 [(2,t25393),(3,t25394),(5,t25395),(6,t25396),(7,t25397)])
theorem t12391_ok : checkTreeNode 12 85 8 [1,3,0,0,2,0,0,0,7,6,5] [] [] t12391 = true := by
  dsimp only [t12391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25392_ok,t25393_ok,t25394_ok,t25395_ok,t25396_ok,t25397_ok]
  decide +kernel
def t12390 : CertTree := (.branch false t25386 [(2,t25387),(3,t25388),(5,t25389),(6,t25390),(8,t25391)])
theorem t12390_ok : checkTreeNode 12 85 8 [1,3,0,0,2,0,0,7,0,6,5] [] [] t12390 = true := by
  dsimp only [t12390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25386_ok,t25387_ok,t25388_ok,t25389_ok,t25390_ok,t25391_ok]
  decide +kernel
def t12389 : CertTree := (.branch false t25380 [(2,t25381),(3,t25382),(5,t25383),(7,t25384),(8,t25385)])
theorem t12389_ok : checkTreeNode 12 85 8 [1,3,0,0,2,0,7,0,0,6,5] [] [] t12389 = true := by
  dsimp only [t12389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25380_ok,t25381_ok,t25382_ok,t25383_ok,t25384_ok,t25385_ok]
  decide +kernel
def t12388 : CertTree := (.branch false t25374 [(2,t25375),(3,t25376),(6,t25377),(7,t25378),(8,t25379)])
theorem t12388_ok : checkTreeNode 12 85 8 [1,3,0,0,2,7,0,0,0,6,5] [] [] t12388 = true := by
  dsimp only [t12388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25374_ok,t25375_ok,t25376_ok,t25377_ok,t25378_ok,t25379_ok]
  decide +kernel
def t12387 : CertTree := (.dual 10003 [(526,p 0x175d5448314398834518828c2),(527,p 0x175d544831439882c518828c2),(526,p 0xaa279a318a)] [])
theorem t12387_ok : checkTreeNode 12 85 8 [1,3,0,7,2,0,0,0,0,6,5] [] [] t12387 = true := by
  decide +kernel
def t12386 : CertTree := (.conflictDup 0 3 9 11)
theorem t12386_ok : checkTreeNode 12 85 8 [1,3,7,0,2,0,0,0,0,6,5] [] [] t12386 = true := by
  decide +kernel
def t12385 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t12385_ok : checkTreeNode 12 85 8 [1,3,0,0,2,0,0,0,0,6,5] [7] [] t12385 = true := by
  decide +kernel
def t12384 : CertTree := (.branch false t25368 [(2,t25369),(3,t25370),(5,t25371),(6,t25372),(7,t25373)])
theorem t12384_ok : checkTreeNode 12 85 8 [1,3,0,0,2,0,0,0,6,7,5] [] [] t12384 = true := by
  dsimp only [t12384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25368_ok,t25369_ok,t25370_ok,t25371_ok,t25372_ok,t25373_ok]
  decide +kernel
def t12383 : CertTree := (.branch false t25362 [(2,t25363),(3,t25364),(5,t25365),(6,t25366),(9,t25367)])
theorem t12383_ok : checkTreeNode 12 85 8 [1,3,0,0,2,0,0,7,6,0,5] [] [] t12383 = true := by
  dsimp only [t12383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25362_ok,t25363_ok,t25364_ok,t25365_ok,t25366_ok,t25367_ok]
  decide +kernel
def t12382 : CertTree := (.branch false t25356 [(2,t25357),(3,t25358),(5,t25359),(7,t25360),(9,t25361)])
theorem t12382_ok : checkTreeNode 12 85 8 [1,3,0,0,2,0,7,0,6,0,5] [] [] t12382 = true := by
  dsimp only [t12382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25356_ok,t25357_ok,t25358_ok,t25359_ok,t25360_ok,t25361_ok]
  decide +kernel
def t12381 : CertTree := (.branch false t25350 [(2,t25351),(3,t25352),(6,t25353),(7,t25354),(9,t25355)])
theorem t12381_ok : checkTreeNode 12 85 8 [1,3,0,0,2,7,0,0,6,0,5] [] [] t12381 = true := by
  dsimp only [t12381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25350_ok,t25351_ok,t25352_ok,t25353_ok,t25354_ok,t25355_ok]
  decide +kernel
def t12380 : CertTree := (.dual 10 [(1,p 0x2e5a925d54c8314398834518828c2)] [])
theorem t12380_ok : checkTreeNode 12 85 8 [1,3,0,7,2,0,0,0,6,0,5] [] [] t12380 = true := by
  decide +kernel
def t12379 : CertTree := (.dual 10002 [(309,p 0x2e5a925d544831468a41852082902),(206,p 0x2e5a925d344831468a41852082902),(310,p 0x2e5a925d344731468a41852082902),(103,p 0x2e5a9255344731468a41852082902),(825,p 0x2e5a924d13c73142908),(309,p 0x1729492279a318a)] [])
theorem t12379_ok : checkTreeNode 12 85 8 [1,3,7,0,2,0,0,0,6,0,5] [] [] t12379 = true := by
  decide +kernel
def t12378 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t12378_ok : checkTreeNode 12 85 8 [1,3,0,0,2,0,0,0,6,0,5] [7] [] t12378 = true := by
  decide +kernel
def t5424 : CertTree := (.dual 48 [(2,p 0xbaebae990628f34518828c2),(1,p 0xbaeba688e628d2c418820c2),(2,p 0xbaeba288e628d24418820c2),(3,p 0xbae8a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t5424_ok : checkTreeNode 12 85 7 [1,4,0,0,2,0,0,0,0,0,3] [6] [] t5424 = true := by
  decide +kernel
def t5249 : CertTree := (.branch false t12385 [(2,t12386),(3,t12387),(5,t12388),(6,t12389),(7,t12390),(8,t12391)])
theorem t5249_ok : checkTreeNode 12 85 7 [1,3,0,0,2,0,0,0,0,6,5] [] [] t5249 = true := by
  dsimp only [t5249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12385_ok,t12386_ok,t12387_ok,t12388_ok,t12389_ok,t12390_ok,t12391_ok]
  decide +kernel
def t5248 : CertTree := (.branch false t12378 [(2,t12379),(3,t12380),(5,t12381),(6,t12382),(7,t12383),(9,t12384)])
theorem t5248_ok : checkTreeNode 12 85 7 [1,3,0,0,2,0,0,0,6,0,5] [] [] t5248 = true := by
  dsimp only [t5248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12378_ok,t12379_ok,t12380_ok,t12381_ok,t12382_ok,t12383_ok,t12384_ok]
  decide +kernel
end Pure12L85
