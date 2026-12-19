import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211239 : CertTree := (.conflictDup 1 4 7 11)
theorem t211239_ok : checkTreeNode 12 85 20 [1,4,8,19,3,7,11,6,9,14,2] [] [] t211239 = true := by
  decide +kernel
def t211238 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t211238_ok : checkTreeNode 12 85 20 [1,4,8,0,3,7,11,6,9,14,2] [19] [] t211238 = true := by
  decide +kernel
def t211169 : CertTree := (.branch false t211238 [(3,t211239)])
theorem t211169_ok : checkTreeNode 12 85 19 [1,4,8,0,3,7,11,6,9,14,2] [] [] t211169 = true := by
  dsimp only [t211169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211238_ok,t211239_ok]
  decide +kernel
def t211026 : CertTree := (.advance 5 7 t211169)
theorem t211026_ok : checkTreeNode 12 85 18 [1,4,8,0,3,7,11,6,9,14,2] [] [] t211026 = true := by
  dsimp only [t211026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211169_ok]
  decide +kernel
def t210573 : CertTree := (.advance 6 8 t211026)
theorem t210573_ok : checkTreeNode 12 85 17 [1,4,8,0,3,7,11,6,9,14,2] [] [] t210573 = true := by
  dsimp only [t210573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211026_ok]
  decide +kernel
def t209262 : CertTree := (.conflictDup 4 8 8 11)
theorem t209262_ok : checkTreeNode 12 85 16 [1,4,0,11,3,9,7,6,15,8,2] [] [] t209262 = true := by
  decide +kernel
def t209261 : CertTree := (.conflictDup 1 3 4 7)
theorem t209261_ok : checkTreeNode 12 85 16 [1,4,15,11,3,9,7,6,0,8,2] [] [] t209261 = true := by
  decide +kernel
def t209260 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209260_ok : checkTreeNode 12 85 16 [1,4,0,11,3,9,7,6,0,8,2] [15] [] t209260 = true := by
  decide +kernel
def t209259 : CertTree := (.conflictDup 3 6 8 10)
theorem t209259_ok : checkTreeNode 12 85 16 [1,4,0,9,3,11,7,6,15,8,2] [] [] t209259 = true := by
  decide +kernel
def t209258 : CertTree := (.conflictDup 2 4 5 8)
theorem t209258_ok : checkTreeNode 12 85 16 [1,4,15,9,3,11,7,6,0,8,2] [] [] t209258 = true := by
  decide +kernel
def t209257 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209257_ok : checkTreeNode 12 85 16 [1,4,0,9,3,11,7,6,0,8,2] [15] [] t209257 = true := by
  decide +kernel
def t209256 : CertTree := (.advance 9 11 t210573)
theorem t209256_ok : checkTreeNode 12 85 16 [1,4,8,0,3,7,11,6,9,14,2] [] [] t209256 = true := by
  dsimp only [t209256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210573_ok]
  decide +kernel
def t205162 : CertTree := (.branch false t209260 [(2,t209261),(8,t209262)])
theorem t205162_ok : checkTreeNode 12 85 15 [1,4,0,11,3,9,7,6,0,8,2] [] [] t205162 = true := by
  dsimp only [t205162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209260_ok,t209261_ok,t209262_ok]
  decide +kernel
def t205161 : CertTree := (.conflictDup 5 7 8 11)
theorem t205161_ok : checkTreeNode 12 85 15 [1,4,0,9,3,14,7,6,11,8,2] [] [] t205161 = true := by
  decide +kernel
def t205160 : CertTree := (.conflictDup 0 3 8 10)
theorem t205160_ok : checkTreeNode 12 85 15 [1,4,14,9,3,0,7,6,11,8,2] [] [] t205160 = true := by
  decide +kernel
def t205159 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205159_ok : checkTreeNode 12 85 15 [1,4,0,9,3,0,7,6,11,8,2] [14] [] t205159 = true := by
  decide +kernel
def t205158 : CertTree := (.branch false t209257 [(2,t209258),(8,t209259)])
theorem t205158_ok : checkTreeNode 12 85 15 [1,4,0,9,3,11,7,6,0,8,2] [] [] t205158 = true := by
  dsimp only [t205158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209257_ok,t209258_ok,t209259_ok]
  decide +kernel
def t205157 : CertTree := (.advance 7 9 t209256)
theorem t205157_ok : checkTreeNode 12 85 15 [1,4,8,0,3,7,11,6,9,14,2] [] [] t205157 = true := by
  dsimp only [t205157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209256_ok]
  decide +kernel
def t205156 : CertTree := (.conflictDup 1 4 6 9)
theorem t205156_ok : checkTreeNode 12 85 15 [1,4,8,14,3,7,11,6,9,0,2] [] [] t205156 = true := by
  decide +kernel
def t205155 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t205155_ok : checkTreeNode 12 85 15 [1,4,8,0,3,7,11,6,9,0,2] [14] [] t205155 = true := by
  decide +kernel
def t194385 : CertTree := (.advance 3 5 t205162)
theorem t194385_ok : checkTreeNode 12 85 14 [1,4,0,11,3,9,7,6,0,8,2] [] [] t194385 = true := by
  dsimp only [t194385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205162_ok]
  decide +kernel
def t194384 : CertTree := (.branch false t205159 [(2,t205160),(5,t205161)])
theorem t194384_ok : checkTreeNode 12 85 14 [1,4,0,9,3,0,7,6,11,8,2] [] [] t194384 = true := by
  dsimp only [t194384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205159_ok,t205160_ok,t205161_ok]
  decide +kernel
def t194383 : CertTree := (.advance 4 6 t205158)
theorem t194383_ok : checkTreeNode 12 85 14 [1,4,0,9,3,11,7,6,0,8,2] [] [] t194383 = true := by
  dsimp only [t194383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205158_ok]
  decide +kernel
def t194382 : CertTree := (.conflictDup 6 8 8 11)
theorem t194382_ok : checkTreeNode 12 85 14 [1,4,0,12,3,7,13,6,8,9,2] [] [] t194382 = true := by
  decide +kernel
def t194381 : CertTree := (.conflictDup 1 3 8 10)
theorem t194381_ok : checkTreeNode 12 85 14 [1,4,13,12,3,7,0,6,8,9,2] [] [] t194381 = true := by
  decide +kernel
def t194380 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t194380_ok : checkTreeNode 12 85 14 [1,4,0,12,3,7,0,6,8,9,2] [13] [] t194380 = true := by
  decide +kernel
def t194379 : CertTree := (.branch false t205155 [(3,t205156),(9,t205157)])
theorem t194379_ok : checkTreeNode 12 85 14 [1,4,8,0,3,7,11,6,9,0,2] [] [] t194379 = true := by
  dsimp only [t194379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205155_ok,t205156_ok,t205157_ok]
  decide +kernel
def t194378 : CertTree := (.conflictDup 5 7 7 11)
theorem t194378_ok : checkTreeNode 12 85 14 [1,4,0,7,3,13,12,6,8,9,2] [] [] t194378 = true := by
  decide +kernel
def t194377 : CertTree := (.conflictDup 1 3 8 10)
theorem t194377_ok : checkTreeNode 12 85 14 [1,4,13,7,3,0,12,6,8,9,2] [] [] t194377 = true := by
  decide +kernel
def t194376 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194376_ok : checkTreeNode 12 85 14 [1,4,0,7,3,0,12,6,8,9,2] [13] [] t194376 = true := by
  decide +kernel
def t194375 : CertTree := (.conflictDup 6 8 8 11)
theorem t194375_ok : checkTreeNode 12 85 14 [1,4,0,7,3,12,13,6,8,9,2] [] [] t194375 = true := by
  decide +kernel
def t194374 : CertTree := (.conflictDup 1 3 8 10)
theorem t194374_ok : checkTreeNode 12 85 14 [1,4,13,7,3,12,0,6,8,9,2] [] [] t194374 = true := by
  decide +kernel
def t194373 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t194373_ok : checkTreeNode 12 85 14 [1,4,0,7,3,12,0,6,8,9,2] [13] [] t194373 = true := by
  decide +kernel
def t172765 : CertTree := (.conflictDup 5 7 8 11)
theorem t172765_ok : checkTreeNode 12 85 13 [1,4,0,11,3,12,7,6,9,8,2] [] [] t172765 = true := by
  decide +kernel
def t172764 : CertTree := (.conflictDup 0 3 8 10)
theorem t172764_ok : checkTreeNode 12 85 13 [1,4,12,11,3,0,7,6,9,8,2] [] [] t172764 = true := by
  decide +kernel
def t172763 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172763_ok : checkTreeNode 12 85 13 [1,4,0,11,3,0,7,6,9,8,2] [12] [] t172763 = true := by
  decide +kernel
def t172762 : CertTree := (.advance 6 8 t194385)
theorem t172762_ok : checkTreeNode 12 85 13 [1,4,0,11,3,9,7,6,0,8,2] [] [] t172762 = true := by
  dsimp only [t172762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194385_ok]
  decide +kernel
def t172761 : CertTree := (.advance 6 8 t194384)
theorem t172761_ok : checkTreeNode 12 85 13 [1,4,0,9,3,0,7,6,11,8,2] [] [] t172761 = true := by
  dsimp only [t172761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194384_ok]
  decide +kernel
def t172760 : CertTree := (.advance 6 8 t194383)
theorem t172760_ok : checkTreeNode 12 85 13 [1,4,0,9,3,11,7,6,0,8,2] [] [] t172760 = true := by
  dsimp only [t172760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194383_ok]
  decide +kernel
def t172759 : CertTree := (.conflictDup 5 7 8 11)
theorem t172759_ok : checkTreeNode 12 85 13 [1,4,0,0,3,7,12,6,8,9,2] [] [] t172759 = true := by
  decide +kernel
def t172758 : CertTree := (.branch false t194380 [(2,t194381),(6,t194382)])
theorem t172758_ok : checkTreeNode 12 85 13 [1,4,0,12,3,7,0,6,8,9,2] [] [] t172758 = true := by
  dsimp only [t172758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194380_ok,t194381_ok,t194382_ok]
  decide +kernel
def t172757 : CertTree := (.conflictDup 0 3 8 10)
theorem t172757_ok : checkTreeNode 12 85 13 [1,4,12,0,3,7,0,6,8,9,2] [] [] t172757 = true := by
  decide +kernel
def t172756 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t172756_ok : checkTreeNode 12 85 13 [1,4,0,0,3,7,0,6,8,9,2] [12] [] t172756 = true := by
  decide +kernel
def t172755 : CertTree := (.conflictDup 5 8 8 10)
theorem t172755_ok : checkTreeNode 12 85 13 [1,4,0,0,3,7,8,6,12,9,2] [] [] t172755 = true := by
  decide +kernel
def t172754 : CertTree := (.conflictDup 3 5 5 7)
theorem t172754_ok : checkTreeNode 12 85 13 [1,4,0,12,3,7,8,6,0,9,2] [] [] t172754 = true := by
  decide +kernel
def t172753 : CertTree := (.dual 2 [(1,p 0x4c94a02908)] [])
theorem t172753_ok : checkTreeNode 12 85 13 [1,4,12,0,3,7,8,6,0,9,2] [] [] t172753 = true := by
  decide +kernel
def t172752 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t172752_ok : checkTreeNode 12 85 13 [1,4,0,0,3,7,8,6,0,9,2] [12] [] t172752 = true := by
  decide +kernel
def t172751 : CertTree := (.advance 0 3 t194379)
theorem t172751_ok : checkTreeNode 12 85 13 [1,4,8,0,3,7,11,6,9,0,2] [] [] t172751 = true := by
  dsimp only [t172751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194379_ok]
  decide +kernel
def t172750 : CertTree := (.branch false t194376 [(2,t194377),(5,t194378)])
theorem t172750_ok : checkTreeNode 12 85 13 [1,4,0,7,3,0,12,6,8,9,2] [] [] t172750 = true := by
  dsimp only [t172750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194376_ok,t194377_ok,t194378_ok]
  decide +kernel
def t172749 : CertTree := (.branch false t194373 [(2,t194374),(6,t194375)])
theorem t172749_ok : checkTreeNode 12 85 13 [1,4,0,7,3,12,0,6,8,9,2] [] [] t172749 = true := by
  dsimp only [t172749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194373_ok,t194374_ok,t194375_ok]
  decide +kernel
def t172748 : CertTree := (.conflictDup 2 4 8 11)
theorem t172748_ok : checkTreeNode 12 85 13 [1,4,12,7,3,0,0,6,8,9,2] [] [] t172748 = true := by
  decide +kernel
def t172747 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t172747_ok : checkTreeNode 12 85 13 [1,4,0,7,3,0,0,6,8,9,2] [12] [] t172747 = true := by
  decide +kernel
def t138497 : CertTree := (.conflictDup 6 8 8 11)
theorem t138497_ok : checkTreeNode 12 85 12 [1,4,0,0,3,9,11,6,7,8,2] [] [] t138497 = true := by
  decide +kernel
def t138496 : CertTree := (.conflictDup 3 6 7 11)
theorem t138496_ok : checkTreeNode 12 85 12 [1,4,0,11,3,9,0,6,7,8,2] [] [] t138496 = true := by
  decide +kernel
def t138495 : CertTree := (.conflictDup 1 3 8 10)
theorem t138495_ok : checkTreeNode 12 85 12 [1,4,11,0,3,9,0,6,7,8,2] [] [] t138495 = true := by
  decide +kernel
def t138494 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138494_ok : checkTreeNode 12 85 12 [1,4,0,0,3,9,0,6,7,8,2] [11] [] t138494 = true := by
  decide +kernel
def t138493 : CertTree := (.conflictDup 6 8 8 11)
theorem t138493_ok : checkTreeNode 12 85 12 [1,4,0,9,3,0,11,6,7,8,2] [] [] t138493 = true := by
  decide +kernel
def t138492 : CertTree := (.conflictDup 3 6 7 11)
theorem t138492_ok : checkTreeNode 12 85 12 [1,4,0,9,3,11,0,6,7,8,2] [] [] t138492 = true := by
  decide +kernel
def t138491 : CertTree := (.conflictDup 1 3 8 10)
theorem t138491_ok : checkTreeNode 12 85 12 [1,4,11,9,3,0,0,6,7,8,2] [] [] t138491 = true := by
  decide +kernel
def t138490 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138490_ok : checkTreeNode 12 85 12 [1,4,0,9,3,0,0,6,7,8,2] [11] [] t138490 = true := by
  decide +kernel
def t138489 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t138489_ok : checkTreeNode 12 85 12 [1,4,0,0,3,11,7,6,9,8,2] [] [] t138489 = true := by
  decide +kernel
def t138488 : CertTree := (.branch false t172763 [(2,t172764),(5,t172765)])
theorem t138488_ok : checkTreeNode 12 85 12 [1,4,0,11,3,0,7,6,9,8,2] [] [] t138488 = true := by
  dsimp only [t138488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172763_ok,t172764_ok,t172765_ok]
  decide +kernel
def t138487 : CertTree := (.conflictDup 1 3 7 9)
theorem t138487_ok : checkTreeNode 12 85 12 [1,4,11,0,3,0,7,6,9,8,2] [] [] t138487 = true := by
  decide +kernel
def t138486 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t138486_ok : checkTreeNode 12 85 12 [1,4,0,0,3,0,7,6,9,8,2] [11] [] t138486 = true := by
  decide +kernel
def t138485 : CertTree := (.conflictDup 4 7 8 10)
theorem t138485_ok : checkTreeNode 12 85 12 [1,4,0,0,3,9,7,6,11,8,2] [] [] t138485 = true := by
  decide +kernel
def t138484 : CertTree := (.advance 4 6 t172762)
theorem t138484_ok : checkTreeNode 12 85 12 [1,4,0,11,3,9,7,6,0,8,2] [] [] t138484 = true := by
  dsimp only [t138484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172762_ok]
  decide +kernel
def t138483 : CertTree := (.conflictDup 0 3 5 7)
theorem t138483_ok : checkTreeNode 12 85 12 [1,4,11,0,3,9,7,6,0,8,2] [] [] t138483 = true := by
  decide +kernel
def t138482 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t138482_ok : checkTreeNode 12 85 12 [1,4,0,0,3,9,7,6,0,8,2] [11] [] t138482 = true := by
  decide +kernel
def t138481 : CertTree := (.advance 3 5 t172761)
theorem t138481_ok : checkTreeNode 12 85 12 [1,4,0,9,3,0,7,6,11,8,2] [] [] t138481 = true := by
  dsimp only [t138481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172761_ok]
  decide +kernel
def t138480 : CertTree := (.advance 3 5 t172760)
theorem t138480_ok : checkTreeNode 12 85 12 [1,4,0,9,3,11,7,6,0,8,2] [] [] t138480 = true := by
  dsimp only [t138480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172760_ok]
  decide +kernel
def t138479 : CertTree := (.dual 10003 [(714,p 0x5cb4a04a4e4483143988),(715,p 0x5cb4a04a4e4473143188)] [])
theorem t138479_ok : checkTreeNode 12 85 12 [1,4,11,9,3,0,7,6,0,8,2] [] [] t138479 = true := by
  decide +kernel
def t138478 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t138478_ok : checkTreeNode 12 85 12 [1,4,0,9,3,0,7,6,0,8,2] [11] [] t138478 = true := by
  decide +kernel
def t138477 : CertTree := (.branch false t172756 [(2,t172757),(3,t172758),(6,t172759)])
theorem t138477_ok : checkTreeNode 12 85 12 [1,4,0,0,3,7,0,6,8,9,2] [] [] t138477 = true := by
  dsimp only [t138477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172756_ok,t172757_ok,t172758_ok,t172759_ok]
  decide +kernel
def t138476 : CertTree := (.conflictDup 3 6 8 10)
theorem t138476_ok : checkTreeNode 12 85 12 [1,4,0,9,3,7,0,6,8,11,2] [] [] t138476 = true := by
  decide +kernel
def t138475 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t138475_ok : checkTreeNode 12 85 12 [1,4,0,9,3,7,11,6,8,0,2] [] [] t138475 = true := by
  decide +kernel
def t138474 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t138474_ok : checkTreeNode 12 85 12 [1,4,11,9,3,7,0,6,8,0,2] [] [] t138474 = true := by
  decide +kernel
def t138473 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t138473_ok : checkTreeNode 12 85 12 [1,4,0,9,3,7,0,6,8,0,2] [11] [] t138473 = true := by
  decide +kernel
def t138472 : CertTree := (.branch false t172752 [(2,t172753),(3,t172754),(8,t172755)])
theorem t138472_ok : checkTreeNode 12 85 12 [1,4,0,0,3,7,8,6,0,9,2] [] [] t138472 = true := by
  dsimp only [t138472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172752_ok,t172753_ok,t172754_ok,t172755_ok]
  decide +kernel
def t138471 : CertTree := (.conflictDup 0 3 9 11)
theorem t138471_ok : checkTreeNode 12 85 12 [1,4,8,0,3,7,0,6,9,11,2] [] [] t138471 = true := by
  decide +kernel
def t138470 : CertTree := (.advance 1 3 t172751)
theorem t138470_ok : checkTreeNode 12 85 12 [1,4,8,0,3,7,11,6,9,0,2] [] [] t138470 = true := by
  dsimp only [t138470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172751_ok]
  decide +kernel
def t138469 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t138469_ok : checkTreeNode 12 85 12 [1,4,8,11,3,7,0,6,9,0,2] [] [] t138469 = true := by
  decide +kernel
def t138468 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t138468_ok : checkTreeNode 12 85 12 [1,4,8,0,3,7,0,6,9,0,2] [11] [] t138468 = true := by
  decide +kernel
def t138467 : CertTree := (.branch false t172747 [(2,t172748),(5,t172749),(6,t172750)])
theorem t138467_ok : checkTreeNode 12 85 12 [1,4,0,7,3,0,0,6,8,9,2] [] [] t138467 = true := by
  dsimp only [t138467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172747_ok,t172748_ok,t172749_ok,t172750_ok]
  decide +kernel
def t138466 : CertTree := (.conflictDup 3 6 8 10)
theorem t138466_ok : checkTreeNode 12 85 12 [1,4,0,7,3,9,0,6,8,11,2] [] [] t138466 = true := by
  decide +kernel
def t138465 : CertTree := (.dual 12 [(1,p 0xb96a48b5205a8e34618830c2)] [])
theorem t138465_ok : checkTreeNode 12 85 12 [1,4,0,7,3,9,11,6,8,0,2] [] [] t138465 = true := by
  decide +kernel
def t138464 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t138464_ok : checkTreeNode 12 85 12 [1,4,11,7,3,9,0,6,8,0,2] [] [] t138464 = true := by
  decide +kernel
def t138463 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t138463_ok : checkTreeNode 12 85 12 [1,4,0,7,3,9,0,6,8,0,2] [11] [] t138463 = true := by
  decide +kernel
def t99812 : CertTree := (.branch false t138494 [(2,t138495),(3,t138496),(6,t138497)])
theorem t99812_ok : checkTreeNode 12 85 11 [1,4,0,0,3,9,0,6,7,8,2] [] [] t99812 = true := by
  dsimp only [t99812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138494_ok,t138495_ok,t138496_ok,t138497_ok]
  decide +kernel
def t99811 : CertTree := (.branch false t138490 [(2,t138491),(5,t138492),(6,t138493)])
theorem t99811_ok : checkTreeNode 12 85 11 [1,4,0,9,3,0,0,6,7,8,2] [] [] t99811 = true := by
  dsimp only [t99811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138490_ok,t138491_ok,t138492_ok,t138493_ok]
  decide +kernel
def t99810 : CertTree := (.conflictDup 5 7 8 11)
theorem t99810_ok : checkTreeNode 12 85 11 [1,4,0,0,3,10,8,6,7,9,2] [] [] t99810 = true := by
  decide +kernel
def t99809 : CertTree := (.conflictDup 3 5 7 9)
theorem t99809_ok : checkTreeNode 12 85 11 [1,4,0,10,3,0,8,6,7,9,2] [] [] t99809 = true := by
  decide +kernel
def t99808 : CertTree := (.conflictDup 1 3 6 8)
theorem t99808_ok : checkTreeNode 12 85 11 [1,4,10,0,3,0,8,6,7,9,2] [] [] t99808 = true := by
  decide +kernel
def t99807 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t99807_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,8,6,7,9,2] [10] [] t99807 = true := by
  decide +kernel
def t99806 : CertTree := (.conflictDup 3 5 9 11)
theorem t99806_ok : checkTreeNode 12 85 11 [1,4,0,9,3,8,0,6,7,10,2] [] [] t99806 = true := by
  decide +kernel
def t99805 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t99805_ok : checkTreeNode 12 85 11 [1,4,0,9,3,8,10,6,7,0,2] [] [] t99805 = true := by
  decide +kernel
def t99804 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t99804_ok : checkTreeNode 12 85 11 [1,4,10,9,3,8,0,6,7,0,2] [] [] t99804 = true := by
  decide +kernel
def t99803 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t99803_ok : checkTreeNode 12 85 11 [1,4,0,9,3,8,0,6,7,0,2] [10] [] t99803 = true := by
  decide +kernel
def t99802 : CertTree := (.conflictDup 4 6 9 11)
theorem t99802_ok : checkTreeNode 12 85 11 [1,4,0,8,3,9,0,6,7,10,2] [] [] t99802 = true := by
  decide +kernel
def t99801 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t99801_ok : checkTreeNode 12 85 11 [1,4,0,8,3,9,10,6,7,0,2] [] [] t99801 = true := by
  decide +kernel
def t99800 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t99800_ok : checkTreeNode 12 85 11 [1,4,10,8,3,9,0,6,7,0,2] [] [] t99800 = true := by
  decide +kernel
def t99799 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t99799_ok : checkTreeNode 12 85 11 [1,4,0,8,3,9,0,6,7,0,2] [10] [] t99799 = true := by
  decide +kernel
def t99798 : CertTree := (.branch false t138486 [(2,t138487),(3,t138488),(5,t138489)])
theorem t99798_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,7,6,9,8,2] [] [] t99798 = true := by
  dsimp only [t99798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138486_ok,t138487_ok,t138488_ok,t138489_ok]
  decide +kernel
def t99797 : CertTree := (.branch false t138482 [(2,t138483),(3,t138484),(8,t138485)])
theorem t99797_ok : checkTreeNode 12 85 11 [1,4,0,0,3,9,7,6,0,8,2] [] [] t99797 = true := by
  dsimp only [t99797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138482_ok,t138483_ok,t138484_ok,t138485_ok]
  decide +kernel
def t99796 : CertTree := (.branch false t138478 [(2,t138479),(5,t138480),(8,t138481)])
theorem t99796_ok : checkTreeNode 12 85 11 [1,4,0,9,3,0,7,6,0,8,2] [] [] t99796 = true := by
  dsimp only [t99796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138478_ok,t138479_ok,t138480_ok,t138481_ok]
  decide +kernel
def t99795 : CertTree := (.conflictDup 5 7 8 10)
theorem t99795_ok : checkTreeNode 12 85 11 [1,4,0,0,3,10,7,6,8,9,2] [] [] t99795 = true := by
  decide +kernel
def t99794 : CertTree := (.conflictDup 3 5 6 8)
theorem t99794_ok : checkTreeNode 12 85 11 [1,4,0,10,3,0,7,6,8,9,2] [] [] t99794 = true := by
  decide +kernel
def t99793 : CertTree := (.conflictDup 1 3 7 9)
theorem t99793_ok : checkTreeNode 12 85 11 [1,4,10,0,3,0,7,6,8,9,2] [] [] t99793 = true := by
  decide +kernel
def t99792 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t99792_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,7,6,8,9,2] [10] [] t99792 = true := by
  decide +kernel
def t99791 : CertTree := (.advance 9 11 t138477)
theorem t99791_ok : checkTreeNode 12 85 11 [1,4,0,0,3,7,0,6,8,9,2] [] [] t99791 = true := by
  dsimp only [t99791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138477_ok]
  decide +kernel
def t99790 : CertTree := (.branch false t138473 [(2,t138474),(6,t138475),(9,t138476)])
theorem t99790_ok : checkTreeNode 12 85 11 [1,4,0,9,3,7,0,6,8,0,2] [] [] t99790 = true := by
  dsimp only [t99790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138473_ok,t138474_ok,t138475_ok,t138476_ok]
  decide +kernel
def t99789 : CertTree := (.advance 9 11 t138472)
theorem t99789_ok : checkTreeNode 12 85 11 [1,4,0,0,3,7,8,6,0,9,2] [] [] t99789 = true := by
  dsimp only [t99789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138472_ok]
  decide +kernel
def t99788 : CertTree := (.branch false t138468 [(3,t138469),(6,t138470),(9,t138471)])
theorem t99788_ok : checkTreeNode 12 85 11 [1,4,8,0,3,7,0,6,9,0,2] [] [] t99788 = true := by
  dsimp only [t99788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138468_ok,t138469_ok,t138470_ok,t138471_ok]
  decide +kernel
def t99787 : CertTree := (.advance 9 11 t138467)
theorem t99787_ok : checkTreeNode 12 85 11 [1,4,0,7,3,0,0,6,8,9,2] [] [] t99787 = true := by
  dsimp only [t99787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138467_ok]
  decide +kernel
def t99786 : CertTree := (.branch false t138463 [(2,t138464),(6,t138465),(9,t138466)])
theorem t99786_ok : checkTreeNode 12 85 11 [1,4,0,7,3,9,0,6,8,0,2] [] [] t99786 = true := by
  dsimp only [t99786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138463_ok,t138464_ok,t138465_ok,t138466_ok]
  decide +kernel
def t61901 : CertTree := (.conflictDup 6 8 8 10)
theorem t61901_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,9,6,7,8,2] [] [] t61901 = true := by
  decide +kernel
def t61900 : CertTree := (.advance 9 11 t99812)
theorem t61900_ok : checkTreeNode 12 85 10 [1,4,0,0,3,9,0,6,7,8,2] [] [] t61900 = true := by
  dsimp only [t61900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99812_ok]
  decide +kernel
def t61899 : CertTree := (.advance 9 11 t99811)
theorem t61899_ok : checkTreeNode 12 85 10 [1,4,0,9,3,0,0,6,7,8,2] [] [] t61899 = true := by
  dsimp only [t61899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99811_ok]
  decide +kernel
def t61898 : CertTree := (.conflictDup 1 3 7 9)
theorem t61898_ok : checkTreeNode 12 85 10 [1,4,9,0,3,0,0,6,7,8,2] [] [] t61898 = true := by
  decide +kernel
def t61897 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t61897_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,0,6,7,8,2] [9] [] t61897 = true := by
  decide +kernel
def t61896 : CertTree := (.branch false t99807 [(2,t99808),(3,t99809),(5,t99810)])
theorem t61896_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,8,6,7,9,2] [] [] t61896 = true := by
  dsimp only [t61896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99807_ok,t99808_ok,t99809_ok,t99810_ok]
  decide +kernel
def t61895 : CertTree := (.dual 10006 [(556,p 0x5cb5245a902d4716a31134618830c2),(1111,p 0xb96a48b1c318818c2)] [])
theorem t61895_ok : checkTreeNode 12 85 10 [1,4,0,0,3,9,8,6,7,0,2] [] [] t61895 = true := by
  decide +kernel
def t61894 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t61894_ok : checkTreeNode 12 85 10 [1,4,0,9,3,0,8,6,7,0,2] [] [] t61894 = true := by
  decide +kernel
def t61893 : CertTree := (.conflictDup 1 3 7 9)
theorem t61893_ok : checkTreeNode 12 85 10 [1,4,9,0,3,0,8,6,7,0,2] [] [] t61893 = true := by
  decide +kernel
def t61892 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t61892_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,8,6,7,0,2] [9] [] t61892 = true := by
  decide +kernel
def t61891 : CertTree := (.conflictDup 4 6 9 11)
theorem t61891_ok : checkTreeNode 12 85 10 [1,4,0,0,3,8,0,6,7,9,2] [] [] t61891 = true := by
  decide +kernel
def t61890 : CertTree := (.dual 10000 [(833,p 0x2e5a922d4816a38f2c518828c2),(834,p 0xb96a48b1c318818c2)] [])
theorem t61890_ok : checkTreeNode 12 85 10 [1,4,0,0,3,8,9,6,7,0,2] [] [] t61890 = true := by
  decide +kernel
def t61889 : CertTree := (.branch false t99803 [(2,t99804),(6,t99805),(9,t99806)])
theorem t61889_ok : checkTreeNode 12 85 10 [1,4,0,9,3,8,0,6,7,0,2] [] [] t61889 = true := by
  dsimp only [t61889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99803_ok,t99804_ok,t99805_ok,t99806_ok]
  decide +kernel
def t61888 : CertTree := (.conflictDup 1 3 7 9)
theorem t61888_ok : checkTreeNode 12 85 10 [1,4,9,0,3,8,0,6,7,0,2] [] [] t61888 = true := by
  decide +kernel
def t61887 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t61887_ok : checkTreeNode 12 85 10 [1,4,0,0,3,8,0,6,7,0,2] [9] [] t61887 = true := by
  decide +kernel
def t61886 : CertTree := (.conflictDup 3 5 9 11)
theorem t61886_ok : checkTreeNode 12 85 10 [1,4,0,8,3,0,0,6,7,9,2] [] [] t61886 = true := by
  decide +kernel
def t61885 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t61885_ok : checkTreeNode 12 85 10 [1,4,0,8,3,0,9,6,7,0,2] [] [] t61885 = true := by
  decide +kernel
def t61884 : CertTree := (.branch false t99799 [(2,t99800),(6,t99801),(9,t99802)])
theorem t61884_ok : checkTreeNode 12 85 10 [1,4,0,8,3,9,0,6,7,0,2] [] [] t61884 = true := by
  dsimp only [t61884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99799_ok,t99800_ok,t99801_ok,t99802_ok]
  decide +kernel
def t61883 : CertTree := (.conflictDup 1 3 7 9)
theorem t61883_ok : checkTreeNode 12 85 10 [1,4,9,8,3,0,0,6,7,0,2] [] [] t61883 = true := by
  decide +kernel
def t61882 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t61882_ok : checkTreeNode 12 85 10 [1,4,0,8,3,0,0,6,7,0,2] [9] [] t61882 = true := by
  decide +kernel
def t61881 : CertTree := (.advance 9 11 t99798)
theorem t61881_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,7,6,9,8,2] [] [] t61881 = true := by
  dsimp only [t61881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99798_ok]
  decide +kernel
def t61880 : CertTree := (.advance 9 11 t99797)
theorem t61880_ok : checkTreeNode 12 85 10 [1,4,0,0,3,9,7,6,0,8,2] [] [] t61880 = true := by
  dsimp only [t61880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99797_ok]
  decide +kernel
def t61879 : CertTree := (.advance 9 11 t99796)
theorem t61879_ok : checkTreeNode 12 85 10 [1,4,0,9,3,0,7,6,0,8,2] [] [] t61879 = true := by
  dsimp only [t61879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99796_ok]
  decide +kernel
def t61878 : CertTree := (.conflictDup 1 3 6 8)
theorem t61878_ok : checkTreeNode 12 85 10 [1,4,9,0,3,0,7,6,0,8,2] [] [] t61878 = true := by
  decide +kernel
def t61877 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t61877_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,7,6,0,8,2] [9] [] t61877 = true := by
  decide +kernel
def t61876 : CertTree := (.branch false t99792 [(2,t99793),(3,t99794),(5,t99795)])
theorem t61876_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,7,6,8,9,2] [] [] t61876 = true := by
  dsimp only [t61876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99792_ok,t99793_ok,t99794_ok,t99795_ok]
  decide +kernel
def t61875 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t61875_ok : checkTreeNode 12 85 10 [1,4,0,0,3,9,7,6,8,0,2] [] [] t61875 = true := by
  decide +kernel
def t61874 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t61874_ok : checkTreeNode 12 85 10 [1,4,0,9,3,0,7,6,8,0,2] [] [] t61874 = true := by
  decide +kernel
def t61873 : CertTree := (.conflictDup 0 3 7 9)
theorem t61873_ok : checkTreeNode 12 85 10 [1,4,9,0,3,0,7,6,8,0,2] [] [] t61873 = true := by
  decide +kernel
def t61872 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t61872_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,7,6,8,0,2] [9] [] t61872 = true := by
  decide +kernel
def t61871 : CertTree := (.conflictDup 4 6 9 11)
theorem t61871_ok : checkTreeNode 12 85 10 [1,4,0,0,3,8,7,6,0,9,2] [] [] t61871 = true := by
  decide +kernel
def t61870 : CertTree := (.conflictDup 5 7 7 9)
theorem t61870_ok : checkTreeNode 12 85 10 [1,4,0,0,3,8,7,6,9,0,2] [] [] t61870 = true := by
  decide +kernel
def t61869 : CertTree := (.dual 10001 [(667,p 0x2eb96940b49c4a4c34518828c2),(333,p 0x175cb4a04a4e34518828c2),(1000,p 0x2a4a52)] [])
theorem t61869_ok : checkTreeNode 12 85 10 [1,4,0,9,3,8,7,6,0,0,2] [] [] t61869 = true := by
  decide +kernel
def t61868 : CertTree := (.conflictDup 1 3 6 8)
theorem t61868_ok : checkTreeNode 12 85 10 [1,4,9,0,3,8,7,6,0,0,2] [] [] t61868 = true := by
  decide +kernel
def t61867 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t61867_ok : checkTreeNode 12 85 10 [1,4,0,0,3,8,7,6,0,0,2] [9] [] t61867 = true := by
  decide +kernel
def t61866 : CertTree := (.advance 4 6 t99791)
theorem t61866_ok : checkTreeNode 12 85 10 [1,4,0,0,3,7,0,6,8,9,2] [] [] t61866 = true := by
  dsimp only [t61866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99791_ok]
  decide +kernel
def t61865 : CertTree := (.dual 10006 [(556,p 0x5cb5245a902d4716a31134618830c2),(1111,p 0xb96a48b1c318818c2)] [])
theorem t61865_ok : checkTreeNode 12 85 10 [1,4,0,0,3,7,9,6,8,0,2] [] [] t61865 = true := by
  decide +kernel
def t61864 : CertTree := (.advance 4 6 t99790)
theorem t61864_ok : checkTreeNode 12 85 10 [1,4,0,9,3,7,0,6,8,0,2] [] [] t61864 = true := by
  dsimp only [t61864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99790_ok]
  decide +kernel
def t61863 : CertTree := (.conflictDup 0 3 7 9)
theorem t61863_ok : checkTreeNode 12 85 10 [1,4,9,0,3,7,0,6,8,0,2] [] [] t61863 = true := by
  decide +kernel
def t61862 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t61862_ok : checkTreeNode 12 85 10 [1,4,0,0,3,7,0,6,8,0,2] [9] [] t61862 = true := by
  decide +kernel
def t61861 : CertTree := (.advance 4 6 t99789)
theorem t61861_ok : checkTreeNode 12 85 10 [1,4,0,0,3,7,8,6,0,9,2] [] [] t61861 = true := by
  dsimp only [t61861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99789_ok]
  decide +kernel
def t61860 : CertTree := (.conflictDup 5 7 7 9)
theorem t61860_ok : checkTreeNode 12 85 10 [1,4,0,0,3,7,8,6,9,0,2] [] [] t61860 = true := by
  decide +kernel
def t61859 : CertTree := (.dual 10001 [(667,p 0x2eb96940b49c4a4c34518828c2),(333,p 0x175cb4a04a4e34518828c2),(1000,p 0x2a4a52)] [])
theorem t61859_ok : checkTreeNode 12 85 10 [1,4,0,9,3,7,8,6,0,0,2] [] [] t61859 = true := by
  decide +kernel
def t61858 : CertTree := (.conflictDup 0 3 6 8)
theorem t61858_ok : checkTreeNode 12 85 10 [1,4,9,0,3,7,8,6,0,0,2] [] [] t61858 = true := by
  decide +kernel
def t61857 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t61857_ok : checkTreeNode 12 85 10 [1,4,0,0,3,7,8,6,0,0,2] [9] [] t61857 = true := by
  decide +kernel
def t61856 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t61856_ok : checkTreeNode 12 85 10 [1,4,8,0,3,7,0,6,0,9,2] [] [] t61856 = true := by
  decide +kernel
def t61855 : CertTree := (.advance 4 6 t99788)
theorem t61855_ok : checkTreeNode 12 85 10 [1,4,8,0,3,7,0,6,9,0,2] [] [] t61855 = true := by
  dsimp only [t61855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99788_ok]
  decide +kernel
def t61854 : CertTree := (.dual 10006 [(455,p 0xbae5a502d2712930949488e41862083102),(1818,p 0x174c94a02108),(1363,p 0x5c94a42108)] [])
theorem t61854_ok : checkTreeNode 12 85 10 [1,4,8,0,3,7,9,6,0,0,2] [] [] t61854 = true := by
  decide +kernel
def t61853 : CertTree := (.conflictDup 1 3 3 5)
theorem t61853_ok : checkTreeNode 12 85 10 [1,4,8,9,3,7,0,6,0,0,2] [] [] t61853 = true := by
  decide +kernel
def t61852 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t61852_ok : checkTreeNode 12 85 10 [1,4,8,0,3,7,0,6,0,0,2] [9] [] t61852 = true := by
  decide +kernel
def t61851 : CertTree := (.advance 3 5 t99787)
theorem t61851_ok : checkTreeNode 12 85 10 [1,4,0,7,3,0,0,6,8,9,2] [] [] t61851 = true := by
  dsimp only [t61851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99787_ok]
  decide +kernel
def t61850 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t61850_ok : checkTreeNode 12 85 10 [1,4,0,7,3,0,9,6,8,0,2] [] [] t61850 = true := by
  decide +kernel
def t61849 : CertTree := (.advance 3 5 t99786)
theorem t61849_ok : checkTreeNode 12 85 10 [1,4,0,7,3,9,0,6,8,0,2] [] [] t61849 = true := by
  dsimp only [t61849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99786_ok]
  decide +kernel
def t61848 : CertTree := (.conflictDup 0 3 7 9)
theorem t61848_ok : checkTreeNode 12 85 10 [1,4,9,7,3,0,0,6,8,0,2] [] [] t61848 = true := by
  decide +kernel
def t61847 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t61847_ok : checkTreeNode 12 85 10 [1,4,0,7,3,0,0,6,8,0,2] [9] [] t61847 = true := by
  decide +kernel
def t32897 : CertTree := (.branch false t61897 [(2,t61898),(3,t61899),(5,t61900),(6,t61901)])
theorem t32897_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,0,6,7,8,2] [] [] t32897 = true := by
  dsimp only [t32897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61897_ok,t61898_ok,t61899_ok,t61900_ok,t61901_ok]
  decide +kernel
def t32896 : CertTree := (.branch false t61892 [(2,t61893),(3,t61894),(5,t61895),(9,t61896)])
theorem t32896_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,8,6,7,0,2] [] [] t32896 = true := by
  dsimp only [t32896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61892_ok,t61893_ok,t61894_ok,t61895_ok,t61896_ok]
  decide +kernel
def t32895 : CertTree := (.branch false t61887 [(2,t61888),(3,t61889),(6,t61890),(9,t61891)])
theorem t32895_ok : checkTreeNode 12 85 9 [1,4,0,0,3,8,0,6,7,0,2] [] [] t32895 = true := by
  dsimp only [t32895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61887_ok,t61888_ok,t61889_ok,t61890_ok,t61891_ok]
  decide +kernel
def t32894 : CertTree := (.branch false t61882 [(2,t61883),(5,t61884),(6,t61885),(9,t61886)])
theorem t32894_ok : checkTreeNode 12 85 9 [1,4,0,8,3,0,0,6,7,0,2] [] [] t32894 = true := by
  dsimp only [t32894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61882_ok,t61883_ok,t61884_ok,t61885_ok,t61886_ok]
  decide +kernel
def t32893 : CertTree := (.conflictDup 0 3 7 9)
theorem t32893_ok : checkTreeNode 12 85 9 [1,4,8,0,3,0,0,6,7,0,2] [] [] t32893 = true := by
  decide +kernel
def t32892 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t32892_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,0,6,7,0,2] [8] [] t32892 = true := by
  decide +kernel
def t32891 : CertTree := (.branch false t61877 [(2,t61878),(3,t61879),(5,t61880),(8,t61881)])
theorem t32891_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,7,6,0,8,2] [] [] t32891 = true := by
  dsimp only [t32891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61877_ok,t61878_ok,t61879_ok,t61880_ok,t61881_ok]
  decide +kernel
def t32890 : CertTree := (.branch false t61872 [(2,t61873),(3,t61874),(5,t61875),(9,t61876)])
theorem t32890_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,7,6,8,0,2] [] [] t32890 = true := by
  dsimp only [t32890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61872_ok,t61873_ok,t61874_ok,t61875_ok,t61876_ok]
  decide +kernel
def t32889 : CertTree := (.branch false t61867 [(2,t61868),(3,t61869),(8,t61870),(9,t61871)])
theorem t32889_ok : checkTreeNode 12 85 9 [1,4,0,0,3,8,7,6,0,0,2] [] [] t32889 = true := by
  dsimp only [t32889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61867_ok,t61868_ok,t61869_ok,t61870_ok,t61871_ok]
  decide +kernel
def t32888 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t32888_ok : checkTreeNode 12 85 9 [1,4,0,8,3,0,7,6,0,0,2] [] [] t32888 = true := by
  decide +kernel
def t32887 : CertTree := (.conflictDup 0 3 6 8)
theorem t32887_ok : checkTreeNode 12 85 9 [1,4,8,0,3,0,7,6,0,0,2] [] [] t32887 = true := by
  decide +kernel
def t32886 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t32886_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,7,6,0,0,2] [8] [] t32886 = true := by
  decide +kernel
def t32885 : CertTree := (.conflictDup 4 6 9 11)
theorem t32885_ok : checkTreeNode 12 85 9 [1,4,0,0,3,7,0,6,0,8,2] [] [] t32885 = true := by
  decide +kernel
def t32884 : CertTree := (.branch false t61862 [(2,t61863),(3,t61864),(6,t61865),(9,t61866)])
theorem t32884_ok : checkTreeNode 12 85 9 [1,4,0,0,3,7,0,6,8,0,2] [] [] t32884 = true := by
  dsimp only [t32884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61862_ok,t61863_ok,t61864_ok,t61865_ok,t61866_ok]
  decide +kernel
def t32883 : CertTree := (.branch false t61857 [(2,t61858),(3,t61859),(8,t61860),(9,t61861)])
theorem t32883_ok : checkTreeNode 12 85 9 [1,4,0,0,3,7,8,6,0,0,2] [] [] t32883 = true := by
  dsimp only [t32883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61857_ok,t61858_ok,t61859_ok,t61860_ok,t61861_ok]
  decide +kernel
def t32882 : CertTree := (.dual 9998 [(833,p 0x175cb4a0b92730839441c834618830c2),(1667,p 0x2e4a52)] [])
theorem t32882_ok : checkTreeNode 12 85 9 [1,4,0,8,3,7,0,6,0,0,2] [] [] t32882 = true := by
  decide +kernel
def t32881 : CertTree := (.branch false t61852 [(3,t61853),(6,t61854),(8,t61855),(9,t61856)])
theorem t32881_ok : checkTreeNode 12 85 9 [1,4,8,0,3,7,0,6,0,0,2] [] [] t32881 = true := by
  dsimp only [t32881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61852_ok,t61853_ok,t61854_ok,t61855_ok,t61856_ok]
  decide +kernel
def t32880 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t32880_ok : checkTreeNode 12 85 9 [1,4,0,0,3,7,0,6,0,0,2] [8] [] t32880 = true := by
  decide +kernel
def t32879 : CertTree := (.conflictDup 3 5 9 11)
theorem t32879_ok : checkTreeNode 12 85 9 [1,4,0,7,3,0,0,6,0,8,2] [] [] t32879 = true := by
  decide +kernel
def t32878 : CertTree := (.branch false t61847 [(2,t61848),(5,t61849),(6,t61850),(9,t61851)])
theorem t32878_ok : checkTreeNode 12 85 9 [1,4,0,7,3,0,0,6,8,0,2] [] [] t32878 = true := by
  dsimp only [t32878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61847_ok,t61848_ok,t61849_ok,t61850_ok,t61851_ok]
  decide +kernel
def t32877 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t32877_ok : checkTreeNode 12 85 9 [1,4,0,7,3,0,8,6,0,0,2] [] [] t32877 = true := by
  decide +kernel
def t32876 : CertTree := (.dual 9998 [(833,p 0x175cb4a0b92730839441c834618830c2),(1667,p 0x2e4a52)] [])
theorem t32876_ok : checkTreeNode 12 85 9 [1,4,0,7,3,8,0,6,0,0,2] [] [] t32876 = true := by
  decide +kernel
def t32875 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t32875_ok : checkTreeNode 12 85 9 [1,4,8,7,3,0,0,6,0,0,2] [] [] t32875 = true := by
  decide +kernel
def t32874 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t32874_ok : checkTreeNode 12 85 9 [1,4,0,7,3,0,0,6,0,0,2] [8] [] t32874 = true := by
  decide +kernel
def t16471 : CertTree := (.branch false t32892 [(2,t32893),(3,t32894),(5,t32895),(6,t32896),(9,t32897)])
theorem t16471_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,0,6,7,0,2] [] [] t16471 = true := by
  dsimp only [t16471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32892_ok,t32893_ok,t32894_ok,t32895_ok,t32896_ok,t32897_ok]
  decide +kernel
def t16470 : CertTree := (.branch false t32886 [(2,t32887),(3,t32888),(5,t32889),(8,t32890),(9,t32891)])
theorem t16470_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,7,6,0,0,2] [] [] t16470 = true := by
  dsimp only [t16470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32886_ok,t32887_ok,t32888_ok,t32889_ok,t32890_ok,t32891_ok]
  decide +kernel
def t16469 : CertTree := (.branch false t32880 [(2,t32881),(3,t32882),(6,t32883),(8,t32884),(9,t32885)])
theorem t16469_ok : checkTreeNode 12 85 8 [1,4,0,0,3,7,0,6,0,0,2] [] [] t16469 = true := by
  dsimp only [t16469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32880_ok,t32881_ok,t32882_ok,t32883_ok,t32884_ok,t32885_ok]
  decide +kernel
def t16468 : CertTree := (.branch false t32874 [(2,t32875),(5,t32876),(6,t32877),(8,t32878),(9,t32879)])
theorem t16468_ok : checkTreeNode 12 85 8 [1,4,0,7,3,0,0,6,0,0,2] [] [] t16468 = true := by
  dsimp only [t16468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32874_ok,t32875_ok,t32876_ok,t32877_ok,t32878_ok,t32879_ok]
  decide +kernel
end Pure12L85
