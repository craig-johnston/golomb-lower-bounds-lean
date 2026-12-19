import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209381 : CertTree := (.conflictDup 3 6 7 10)
theorem t209381_ok : checkTreeNode 12 85 16 [1,8,0,11,3,10,7,5,15,4,2] [] [] t209381 = true := by
  decide +kernel
def t209380 : CertTree := (.conflictDup 0 3 3 6)
theorem t209380_ok : checkTreeNode 12 85 16 [1,8,15,11,3,10,7,5,0,4,2] [] [] t209380 = true := by
  decide +kernel
def t209379 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209379_ok : checkTreeNode 12 85 16 [1,8,0,11,3,10,7,5,0,4,2] [15] [] t209379 = true := by
  decide +kernel
def t209378 : CertTree := (.conflictDup 4 7 8 11)
theorem t209378_ok : checkTreeNode 12 85 16 [1,8,0,10,3,11,7,5,15,4,2] [] [] t209378 = true := by
  decide +kernel
def t209377 : CertTree := (.conflictDup 1 3 5 8)
theorem t209377_ok : checkTreeNode 12 85 16 [1,8,15,10,3,11,7,5,0,4,2] [] [] t209377 = true := by
  decide +kernel
def t209376 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209376_ok : checkTreeNode 12 85 16 [1,8,0,10,3,11,7,5,0,4,2] [15] [] t209376 = true := by
  decide +kernel
def t209375 : CertTree := (.conflictDup 2 4 8 11)
theorem t209375_ok : checkTreeNode 12 85 16 [1,8,10,11,3,13,7,5,15,4,2] [] [] t209375 = true := by
  decide +kernel
def t209374 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209374_ok : checkTreeNode 12 85 16 [1,8,10,11,3,13,7,5,0,4,2] [15] [] t209374 = true := by
  decide +kernel
def t205430 : CertTree := (.conflictDup 3 6 8 10)
theorem t205430_ok : checkTreeNode 12 85 15 [1,4,0,8,12,3,7,6,14,9,2] [] [] t205430 = true := by
  decide +kernel
def t205429 : CertTree := (.conflictDup 2 4 4 7)
theorem t205429_ok : checkTreeNode 12 85 15 [1,4,14,8,12,3,7,6,0,9,2] [] [] t205429 = true := by
  decide +kernel
def t205428 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205428_ok : checkTreeNode 12 85 15 [1,4,0,8,12,3,7,6,0,9,2] [14] [] t205428 = true := by
  decide +kernel
def t205397 : CertTree := (.branch false t209379 [(2,t209380),(8,t209381)])
theorem t205397_ok : checkTreeNode 12 85 15 [1,8,0,11,3,10,7,5,0,4,2] [] [] t205397 = true := by
  dsimp only [t205397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209379_ok,t209380_ok,t209381_ok]
  decide +kernel
def t205396 : CertTree := (.branch false t209376 [(2,t209377),(8,t209378)])
theorem t205396_ok : checkTreeNode 12 85 15 [1,8,0,10,3,11,7,5,0,4,2] [] [] t205396 = true := by
  dsimp only [t205396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209376_ok,t209377_ok,t209378_ok]
  decide +kernel
def t205395 : CertTree := (.conflictDup 0 3 8 11)
theorem t205395_ok : checkTreeNode 12 85 15 [1,8,11,10,3,0,7,5,14,4,2] [] [] t205395 = true := by
  decide +kernel
def t205394 : CertTree := (.conflictDup 2 4 5 7)
theorem t205394_ok : checkTreeNode 12 85 15 [1,8,11,10,3,14,7,5,0,4,2] [] [] t205394 = true := by
  decide +kernel
def t205393 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t205393_ok : checkTreeNode 12 85 15 [1,8,11,10,3,0,7,5,0,4,2] [14] [] t205393 = true := by
  decide +kernel
def t205392 : CertTree := (.branch false t209374 [(8,t209375)])
theorem t205392_ok : checkTreeNode 12 85 15 [1,8,10,11,3,13,7,5,0,4,2] [] [] t205392 = true := by
  dsimp only [t205392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209374_ok,t209375_ok]
  decide +kernel
def t194991 : CertTree := (.branch false t205428 [(2,t205429),(8,t205430)])
theorem t194991_ok : checkTreeNode 12 85 14 [1,4,0,8,12,3,7,6,0,9,2] [] [] t194991 = true := by
  dsimp only [t194991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205428_ok,t205429_ok,t205430_ok]
  decide +kernel
def t194990 : CertTree := (.conflictDup 4 7 7 10)
theorem t194990_ok : checkTreeNode 12 85 14 [1,4,0,7,13,3,9,6,11,8,2] [] [] t194990 = true := by
  decide +kernel
def t194989 : CertTree := (.conflictDup 0 4 7 10)
theorem t194989_ok : checkTreeNode 12 85 14 [1,4,13,7,0,3,9,6,11,8,2] [] [] t194989 = true := by
  decide +kernel
def t194988 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t194988_ok : checkTreeNode 12 85 14 [1,4,0,7,0,3,9,6,11,8,2] [13] [] t194988 = true := by
  decide +kernel
def t194987 : CertTree := (.conflictDup 4 7 8 11)
theorem t194987_ok : checkTreeNode 12 85 14 [1,4,0,7,9,3,11,6,13,8,2] [] [] t194987 = true := by
  decide +kernel
def t194986 : CertTree := (.conflictDup 1 3 6 8)
theorem t194986_ok : checkTreeNode 12 85 14 [1,4,13,7,9,3,11,6,0,8,2] [] [] t194986 = true := by
  decide +kernel
def t194985 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194985_ok : checkTreeNode 12 85 14 [1,4,0,7,9,3,11,6,0,8,2] [13] [] t194985 = true := by
  decide +kernel
def t194905 : CertTree := (.advance 3 5 t205397)
theorem t194905_ok : checkTreeNode 12 85 14 [1,8,0,11,3,10,7,5,0,4,2] [] [] t194905 = true := by
  dsimp only [t194905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205397_ok]
  decide +kernel
def t194904 : CertTree := (.advance 4 6 t205396)
theorem t194904_ok : checkTreeNode 12 85 14 [1,8,0,10,3,11,7,5,0,4,2] [] [] t194904 = true := by
  dsimp only [t194904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205396_ok]
  decide +kernel
def t194903 : CertTree := (.branch false t205393 [(5,t205394),(8,t205395)])
theorem t194903_ok : checkTreeNode 12 85 14 [1,8,11,10,3,0,7,5,0,4,2] [] [] t194903 = true := by
  dsimp only [t194903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205393_ok,t205394_ok,t205395_ok]
  decide +kernel
def t194902 : CertTree := (.conflictDup 0 3 8 11)
theorem t194902_ok : checkTreeNode 12 85 14 [1,8,10,11,3,0,7,5,13,4,2] [] [] t194902 = true := by
  decide +kernel
def t194901 : CertTree := (.advance 3 5 t205392)
theorem t194901_ok : checkTreeNode 12 85 14 [1,8,10,11,3,13,7,5,0,4,2] [] [] t194901 = true := by
  dsimp only [t194901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205392_ok]
  decide +kernel
def t194900 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t194900_ok : checkTreeNode 12 85 14 [1,8,10,11,3,0,7,5,0,4,2] [13] [] t194900 = true := by
  decide +kernel
def t173778 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t173778_ok : checkTreeNode 12 85 13 [1,4,0,8,0,3,7,6,12,9,2] [] [] t173778 = true := by
  decide +kernel
def t173777 : CertTree := (.advance 6 8 t194991)
theorem t173777_ok : checkTreeNode 12 85 13 [1,4,0,8,12,3,7,6,0,9,2] [] [] t173777 = true := by
  dsimp only [t173777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194991_ok]
  decide +kernel
def t173776 : CertTree := (.conflictDup 1 3 5 8)
theorem t173776_ok : checkTreeNode 12 85 13 [1,4,12,8,0,3,7,6,0,9,2] [] [] t173776 = true := by
  decide +kernel
def t173775 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t173775_ok : checkTreeNode 12 85 13 [1,4,0,8,0,3,7,6,0,9,2] [12] [] t173775 = true := by
  decide +kernel
def t173774 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(2,p 0x1218c6)] [])
theorem t173774_ok : checkTreeNode 12 85 13 [1,4,0,0,7,3,12,6,8,9,2] [] [] t173774 = true := by
  decide +kernel
def t173773 : CertTree := (.conflictDup 3 5 8 11)
theorem t173773_ok : checkTreeNode 12 85 13 [1,4,0,12,7,3,0,6,8,9,2] [] [] t173773 = true := by
  decide +kernel
def t173772 : CertTree := (.conflictDup 0 3 8 10)
theorem t173772_ok : checkTreeNode 12 85 13 [1,4,12,0,7,3,0,6,8,9,2] [] [] t173772 = true := by
  decide +kernel
def t173771 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t173771_ok : checkTreeNode 12 85 13 [1,4,0,0,7,3,0,6,8,9,2] [12] [] t173771 = true := by
  decide +kernel
def t173770 : CertTree := (.conflictDup 3 6 7 9)
theorem t173770_ok : checkTreeNode 12 85 13 [1,4,0,8,7,3,0,6,12,9,2] [] [] t173770 = true := by
  decide +kernel
def t173769 : CertTree := (.conflictDup 3 6 6 8)
theorem t173769_ok : checkTreeNode 12 85 13 [1,4,0,8,7,3,12,6,0,9,2] [] [] t173769 = true := by
  decide +kernel
def t173768 : CertTree := (.dual 9 [(1,p 0x5cb4a0992730839439c8)] [])
theorem t173768_ok : checkTreeNode 12 85 13 [1,4,12,8,7,3,0,6,0,9,2] [] [] t173768 = true := by
  decide +kernel
def t173767 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t173767_ok : checkTreeNode 12 85 13 [1,4,0,8,7,3,0,6,0,9,2] [12] [] t173767 = true := by
  decide +kernel
def t173766 : CertTree := (.conflictDup 5 7 7 9)
theorem t173766_ok : checkTreeNode 12 85 13 [1,4,0,7,11,3,12,6,9,8,2] [] [] t173766 = true := by
  decide +kernel
def t173765 : CertTree := (.conflictDup 2 4 8 11)
theorem t173765_ok : checkTreeNode 12 85 13 [1,4,12,7,11,3,0,6,9,8,2] [] [] t173765 = true := by
  decide +kernel
def t173764 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t173764_ok : checkTreeNode 12 85 13 [1,4,0,7,11,3,0,6,9,8,2] [12] [] t173764 = true := by
  decide +kernel
def t173763 : CertTree := (.branch false t194988 [(2,t194989),(4,t194990)])
theorem t173763_ok : checkTreeNode 12 85 13 [1,4,0,7,0,3,9,6,11,8,2] [] [] t173763 = true := by
  dsimp only [t173763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194988_ok,t194989_ok,t194990_ok]
  decide +kernel
def t173762 : CertTree := (.branch false t194985 [(2,t194986),(8,t194987)])
theorem t173762_ok : checkTreeNode 12 85 13 [1,4,0,7,9,3,11,6,0,8,2] [] [] t173762 = true := by
  dsimp only [t173762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194985_ok,t194986_ok,t194987_ok]
  decide +kernel
def t173609 : CertTree := (.advance 4 6 t194905)
theorem t173609_ok : checkTreeNode 12 85 13 [1,8,0,11,3,10,7,5,0,4,2] [] [] t173609 = true := by
  dsimp only [t173609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194905_ok]
  decide +kernel
def t173608 : CertTree := (.advance 3 5 t194904)
theorem t173608_ok : checkTreeNode 12 85 13 [1,8,0,10,3,11,7,5,0,4,2] [] [] t173608 = true := by
  dsimp only [t173608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194904_ok]
  decide +kernel
def t173607 : CertTree := (.advance 3 5 t194903)
theorem t173607_ok : checkTreeNode 12 85 13 [1,8,11,10,3,0,7,5,0,4,2] [] [] t173607 = true := by
  dsimp only [t173607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194903_ok]
  decide +kernel
def t173606 : CertTree := (.branch false t194900 [(5,t194901),(8,t194902)])
theorem t173606_ok : checkTreeNode 12 85 13 [1,8,10,11,3,0,7,5,0,4,2] [] [] t173606 = true := by
  dsimp only [t173606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194900_ok,t194901_ok,t194902_ok]
  decide +kernel
def t139674 : CertTree := (.conflictDup 6 8 8 11)
theorem t139674_ok : checkTreeNode 12 85 12 [1,4,0,0,9,3,11,6,7,8,2] [] [] t139674 = true := by
  decide +kernel
def t139673 : CertTree := (.conflictDup 3 6 7 11)
theorem t139673_ok : checkTreeNode 12 85 12 [1,4,0,11,9,3,0,6,7,8,2] [] [] t139673 = true := by
  decide +kernel
def t139672 : CertTree := (.conflictDup 1 3 8 10)
theorem t139672_ok : checkTreeNode 12 85 12 [1,4,11,0,9,3,0,6,7,8,2] [] [] t139672 = true := by
  decide +kernel
def t139671 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t139671_ok : checkTreeNode 12 85 12 [1,4,0,0,9,3,0,6,7,8,2] [11] [] t139671 = true := by
  decide +kernel
def t139670 : CertTree := (.conflictDup 6 8 8 11)
theorem t139670_ok : checkTreeNode 12 85 12 [1,4,0,9,0,3,11,6,7,8,2] [] [] t139670 = true := by
  decide +kernel
def t139669 : CertTree := (.conflictDup 3 6 7 11)
theorem t139669_ok : checkTreeNode 12 85 12 [1,4,0,9,11,3,0,6,7,8,2] [] [] t139669 = true := by
  decide +kernel
def t139668 : CertTree := (.conflictDup 1 3 8 10)
theorem t139668_ok : checkTreeNode 12 85 12 [1,4,11,9,0,3,0,6,7,8,2] [] [] t139668 = true := by
  decide +kernel
def t139667 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t139667_ok : checkTreeNode 12 85 12 [1,4,0,9,0,3,0,6,7,8,2] [11] [] t139667 = true := by
  decide +kernel
def t139666 : CertTree := (.branch false t173775 [(2,t173776),(4,t173777),(8,t173778)])
theorem t139666_ok : checkTreeNode 12 85 12 [1,4,0,8,0,3,7,6,0,9,2] [] [] t139666 = true := by
  dsimp only [t139666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173775_ok,t173776_ok,t173777_ok,t173778_ok]
  decide +kernel
def t139665 : CertTree := (.branch false t173771 [(2,t173772),(3,t173773),(6,t173774)])
theorem t139665_ok : checkTreeNode 12 85 12 [1,4,0,0,7,3,0,6,8,9,2] [] [] t139665 = true := by
  dsimp only [t139665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173771_ok,t173772_ok,t173773_ok,t173774_ok]
  decide +kernel
def t139664 : CertTree := (.conflictDup 3 6 8 10)
theorem t139664_ok : checkTreeNode 12 85 12 [1,4,0,9,7,3,0,6,8,11,2] [] [] t139664 = true := by
  decide +kernel
def t139663 : CertTree := (.conflictDup 5 7 7 9)
theorem t139663_ok : checkTreeNode 12 85 12 [1,4,0,9,7,3,11,6,8,0,2] [] [] t139663 = true := by
  decide +kernel
def t139662 : CertTree := (.conflictDup 0 3 3 5)
theorem t139662_ok : checkTreeNode 12 85 12 [1,4,11,9,7,3,0,6,8,0,2] [] [] t139662 = true := by
  decide +kernel
def t139661 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t139661_ok : checkTreeNode 12 85 12 [1,4,0,9,7,3,0,6,8,0,2] [11] [] t139661 = true := by
  decide +kernel
def t139660 : CertTree := (.branch false t173767 [(2,t173768),(6,t173769),(8,t173770)])
theorem t139660_ok : checkTreeNode 12 85 12 [1,4,0,8,7,3,0,6,0,9,2] [] [] t139660 = true := by
  dsimp only [t139660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173767_ok,t173768_ok,t173769_ok,t173770_ok]
  decide +kernel
def t139659 : CertTree := (.conflictDup 0 3 9 11)
theorem t139659_ok : checkTreeNode 12 85 12 [1,4,8,0,7,3,0,6,9,11,2] [] [] t139659 = true := by
  decide +kernel
def t139658 : CertTree := (.dual 10000 [(769,p 0xb96a48b52078c41862083102),(2693,p 0x5a94)] [])
theorem t139658_ok : checkTreeNode 12 85 12 [1,4,8,0,7,3,11,6,9,0,2] [] [] t139658 = true := by
  decide +kernel
def t139657 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t139657_ok : checkTreeNode 12 85 12 [1,4,8,11,7,3,0,6,9,0,2] [] [] t139657 = true := by
  decide +kernel
def t139656 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t139656_ok : checkTreeNode 12 85 12 [1,4,8,0,7,3,0,6,9,0,2] [11] [] t139656 = true := by
  decide +kernel
def t139655 : CertTree := (.conflictDup 6 8 8 10)
theorem t139655_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,11,6,9,8,2] [] [] t139655 = true := by
  decide +kernel
def t139654 : CertTree := (.branch false t173764 [(2,t173765),(6,t173766)])
theorem t139654_ok : checkTreeNode 12 85 12 [1,4,0,7,11,3,0,6,9,8,2] [] [] t139654 = true := by
  dsimp only [t139654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173764_ok,t173765_ok,t173766_ok]
  decide +kernel
def t139653 : CertTree := (.conflictDup 0 4 7 10)
theorem t139653_ok : checkTreeNode 12 85 12 [1,4,11,7,0,3,0,6,9,8,2] [] [] t139653 = true := by
  decide +kernel
def t139652 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t139652_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,0,6,9,8,2] [11] [] t139652 = true := by
  decide +kernel
def t139651 : CertTree := (.advance 5 7 t173763)
theorem t139651_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,9,6,11,8,2] [] [] t139651 = true := by
  dsimp only [t139651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173763_ok]
  decide +kernel
def t139650 : CertTree := (.conflictDup 3 5 5 8)
theorem t139650_ok : checkTreeNode 12 85 12 [1,4,0,7,11,3,9,6,0,8,2] [] [] t139650 = true := by
  decide +kernel
def t139649 : CertTree := (.conflictDup 1 3 6 8)
theorem t139649_ok : checkTreeNode 12 85 12 [1,4,11,7,0,3,9,6,0,8,2] [] [] t139649 = true := by
  decide +kernel
def t139648 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t139648_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,9,6,0,8,2] [11] [] t139648 = true := by
  decide +kernel
def t139647 : CertTree := (.conflictDup 3 6 8 10)
theorem t139647_ok : checkTreeNode 12 85 12 [1,4,0,7,9,3,0,6,11,8,2] [] [] t139647 = true := by
  decide +kernel
def t139646 : CertTree := (.advance 4 6 t173762)
theorem t139646_ok : checkTreeNode 12 85 12 [1,4,0,7,9,3,11,6,0,8,2] [] [] t139646 = true := by
  dsimp only [t139646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173762_ok]
  decide +kernel
def t139645 : CertTree := (.conflictDup 0 3 3 5)
theorem t139645_ok : checkTreeNode 12 85 12 [1,4,11,7,9,3,0,6,0,8,2] [] [] t139645 = true := by
  decide +kernel
def t139644 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t139644_ok : checkTreeNode 12 85 12 [1,4,0,7,9,3,0,6,0,8,2] [11] [] t139644 = true := by
  decide +kernel
def t139476 : CertTree := (.conflictDup 1 3 8 11)
theorem t139476_ok : checkTreeNode 12 85 12 [1,9,8,0,3,0,7,5,11,4,2] [] [] t139476 = true := by
  decide +kernel
def t139475 : CertTree := (.conflictDup 0 3 5 7)
theorem t139475_ok : checkTreeNode 12 85 12 [1,9,8,0,3,11,7,5,0,4,2] [] [] t139475 = true := by
  decide +kernel
def t139474 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t139474_ok : checkTreeNode 12 85 12 [1,9,8,11,3,0,7,5,0,4,2] [] [] t139474 = true := by
  decide +kernel
def t139473 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t139473_ok : checkTreeNode 12 85 12 [1,9,8,0,3,0,7,5,0,4,2] [11] [] t139473 = true := by
  decide +kernel
def t139472 : CertTree := (.conflictDup 5 7 8 11)
theorem t139472_ok : checkTreeNode 12 85 12 [1,8,0,0,3,10,7,5,11,4,2] [] [] t139472 = true := by
  decide +kernel
def t139471 : CertTree := (.advance 6 8 t173609)
theorem t139471_ok : checkTreeNode 12 85 12 [1,8,0,11,3,10,7,5,0,4,2] [] [] t139471 = true := by
  dsimp only [t139471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173609_ok]
  decide +kernel
def t139470 : CertTree := (.conflictDup 0 3 4 7)
theorem t139470_ok : checkTreeNode 12 85 12 [1,8,11,0,3,10,7,5,0,4,2] [] [] t139470 = true := by
  decide +kernel
def t139469 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t139469_ok : checkTreeNode 12 85 12 [1,8,0,0,3,10,7,5,0,4,2] [11] [] t139469 = true := by
  decide +kernel
def t139468 : CertTree := (.dual 5001 [(469,p 0x44831439882c518828c2),(156,p 0x44831439882c318818c2)] [])
theorem t139468_ok : checkTreeNode 12 85 12 [1,8,0,10,3,0,7,5,11,4,2] [] [] t139468 = true := by
  decide +kernel
def t139467 : CertTree := (.advance 6 8 t173608)
theorem t139467_ok : checkTreeNode 12 85 12 [1,8,0,10,3,11,7,5,0,4,2] [] [] t139467 = true := by
  dsimp only [t139467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173608_ok]
  decide +kernel
def t139466 : CertTree := (.advance 6 8 t173607)
theorem t139466_ok : checkTreeNode 12 85 12 [1,8,11,10,3,0,7,5,0,4,2] [] [] t139466 = true := by
  dsimp only [t139466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173607_ok]
  decide +kernel
def t139465 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t139465_ok : checkTreeNode 12 85 12 [1,8,0,10,3,0,7,5,0,4,2] [11] [] t139465 = true := by
  decide +kernel
def t139464 : CertTree := (.dual 6 [(1,p 0x44831458a41842082102)] [])
theorem t139464_ok : checkTreeNode 12 85 12 [1,8,10,0,3,0,7,5,11,4,2] [] [] t139464 = true := by
  decide +kernel
def t139463 : CertTree := (.conflictDup 1 3 5 7)
theorem t139463_ok : checkTreeNode 12 85 12 [1,8,10,0,3,11,7,5,0,4,2] [] [] t139463 = true := by
  decide +kernel
def t139462 : CertTree := (.advance 6 8 t173606)
theorem t139462_ok : checkTreeNode 12 85 12 [1,8,10,11,3,0,7,5,0,4,2] [] [] t139462 = true := by
  dsimp only [t139462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173606_ok]
  decide +kernel
def t139461 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t139461_ok : checkTreeNode 12 85 12 [1,8,10,0,3,0,7,5,0,4,2] [11] [] t139461 = true := by
  decide +kernel
def t100905 : CertTree := (.branch false t139671 [(2,t139672),(3,t139673),(6,t139674)])
theorem t100905_ok : checkTreeNode 12 85 11 [1,4,0,0,9,3,0,6,7,8,2] [] [] t100905 = true := by
  dsimp only [t100905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139671_ok,t139672_ok,t139673_ok,t139674_ok]
  decide +kernel
def t100904 : CertTree := (.branch false t139667 [(2,t139668),(4,t139669),(6,t139670)])
theorem t100904_ok : checkTreeNode 12 85 11 [1,4,0,9,0,3,0,6,7,8,2] [] [] t100904 = true := by
  dsimp only [t100904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139667_ok,t139668_ok,t139669_ok,t139670_ok]
  decide +kernel
def t100903 : CertTree := (.conflictDup 3 5 8 10)
theorem t100903_ok : checkTreeNode 12 85 11 [1,4,0,9,8,3,0,6,7,10,2] [] [] t100903 = true := by
  decide +kernel
def t100902 : CertTree := (.conflictDup 5 7 7 9)
theorem t100902_ok : checkTreeNode 12 85 11 [1,4,0,9,8,3,10,6,7,0,2] [] [] t100902 = true := by
  decide +kernel
def t100901 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t100901_ok : checkTreeNode 12 85 11 [1,4,10,9,8,3,0,6,7,0,2] [] [] t100901 = true := by
  decide +kernel
def t100900 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t100900_ok : checkTreeNode 12 85 11 [1,4,0,9,8,3,0,6,7,0,2] [10] [] t100900 = true := by
  decide +kernel
def t100899 : CertTree := (.conflictDup 6 8 8 10)
theorem t100899_ok : checkTreeNode 12 85 11 [1,4,0,8,0,3,10,6,7,9,2] [] [] t100899 = true := by
  decide +kernel
def t100898 : CertTree := (.conflictDup 3 5 8 11)
theorem t100898_ok : checkTreeNode 12 85 11 [1,4,0,8,10,3,0,6,7,9,2] [] [] t100898 = true := by
  decide +kernel
def t100897 : CertTree := (.conflictDup 2 4 8 11)
theorem t100897_ok : checkTreeNode 12 85 11 [1,4,10,8,0,3,0,6,7,9,2] [] [] t100897 = true := by
  decide +kernel
def t100896 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t100896_ok : checkTreeNode 12 85 11 [1,4,0,8,0,3,0,6,7,9,2] [10] [] t100896 = true := by
  decide +kernel
def t100895 : CertTree := (.conflictDup 4 6 9 11)
theorem t100895_ok : checkTreeNode 12 85 11 [1,4,0,8,9,3,0,6,7,10,2] [] [] t100895 = true := by
  decide +kernel
def t100894 : CertTree := (.conflictDup 5 7 7 9)
theorem t100894_ok : checkTreeNode 12 85 11 [1,4,0,8,9,3,10,6,7,0,2] [] [] t100894 = true := by
  decide +kernel
def t100893 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t100893_ok : checkTreeNode 12 85 11 [1,4,10,8,9,3,0,6,7,0,2] [] [] t100893 = true := by
  decide +kernel
def t100892 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t100892_ok : checkTreeNode 12 85 11 [1,4,0,8,9,3,0,6,7,0,2] [10] [] t100892 = true := by
  decide +kernel
def t100891 : CertTree := (.advance 9 11 t139666)
theorem t100891_ok : checkTreeNode 12 85 11 [1,4,0,8,0,3,7,6,0,9,2] [] [] t100891 = true := by
  dsimp only [t100891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139666_ok]
  decide +kernel
def t100890 : CertTree := (.advance 9 11 t139665)
theorem t100890_ok : checkTreeNode 12 85 11 [1,4,0,0,7,3,0,6,8,9,2] [] [] t100890 = true := by
  dsimp only [t100890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139665_ok]
  decide +kernel
def t100889 : CertTree := (.branch false t139661 [(2,t139662),(6,t139663),(9,t139664)])
theorem t100889_ok : checkTreeNode 12 85 11 [1,4,0,9,7,3,0,6,8,0,2] [] [] t100889 = true := by
  dsimp only [t100889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139661_ok,t139662_ok,t139663_ok,t139664_ok]
  decide +kernel
def t100888 : CertTree := (.advance 9 11 t139660)
theorem t100888_ok : checkTreeNode 12 85 11 [1,4,0,8,7,3,0,6,0,9,2] [] [] t100888 = true := by
  dsimp only [t100888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139660_ok]
  decide +kernel
def t100887 : CertTree := (.branch false t139656 [(3,t139657),(6,t139658),(9,t139659)])
theorem t100887_ok : checkTreeNode 12 85 11 [1,4,8,0,7,3,0,6,9,0,2] [] [] t100887 = true := by
  dsimp only [t100887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139656_ok,t139657_ok,t139658_ok,t139659_ok]
  decide +kernel
def t100886 : CertTree := (.branch false t139652 [(2,t139653),(4,t139654),(6,t139655)])
theorem t100886_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,0,6,9,8,2] [] [] t100886 = true := by
  dsimp only [t100886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139652_ok,t139653_ok,t139654_ok,t139655_ok]
  decide +kernel
def t100885 : CertTree := (.branch false t139648 [(2,t139649),(4,t139650),(8,t139651)])
theorem t100885_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,9,6,0,8,2] [] [] t100885 = true := by
  dsimp only [t100885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139648_ok,t139649_ok,t139650_ok,t139651_ok]
  decide +kernel
def t100884 : CertTree := (.branch false t139644 [(2,t139645),(6,t139646),(8,t139647)])
theorem t100884_ok : checkTreeNode 12 85 11 [1,4,0,7,9,3,0,6,0,8,2] [] [] t100884 = true := by
  dsimp only [t100884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139644_ok,t139645_ok,t139646_ok,t139647_ok]
  decide +kernel
def t100883 : CertTree := (.conflictDup 5 8 8 11)
theorem t100883_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,10,6,8,9,2] [] [] t100883 = true := by
  decide +kernel
def t100882 : CertTree := (.conflictDup 3 5 8 10)
theorem t100882_ok : checkTreeNode 12 85 11 [1,4,0,7,10,3,0,6,8,9,2] [] [] t100882 = true := by
  decide +kernel
def t100881 : CertTree := (.conflictDup 2 4 8 10)
theorem t100881_ok : checkTreeNode 12 85 11 [1,4,10,7,0,3,0,6,8,9,2] [] [] t100881 = true := by
  decide +kernel
def t100880 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t100880_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,0,6,8,9,2] [10] [] t100880 = true := by
  decide +kernel
def t100879 : CertTree := (.conflictDup 4 6 9 11)
theorem t100879_ok : checkTreeNode 12 85 11 [1,4,0,7,9,3,0,6,8,10,2] [] [] t100879 = true := by
  decide +kernel
def t100878 : CertTree := (.conflictDup 3 5 6 8)
theorem t100878_ok : checkTreeNode 12 85 11 [1,4,0,7,9,3,10,6,8,0,2] [] [] t100878 = true := by
  decide +kernel
def t100877 : CertTree := (.conflictDup 1 3 7 9)
theorem t100877_ok : checkTreeNode 12 85 11 [1,4,10,7,9,3,0,6,8,0,2] [] [] t100877 = true := by
  decide +kernel
def t100876 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t100876_ok : checkTreeNode 12 85 11 [1,4,0,7,9,3,0,6,8,0,2] [10] [] t100876 = true := by
  decide +kernel
def t100733 : CertTree := (.branch false t139473 [(3,t139474),(5,t139475),(8,t139476)])
theorem t100733_ok : checkTreeNode 12 85 11 [1,9,8,0,3,0,7,5,0,4,2] [] [] t100733 = true := by
  dsimp only [t100733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139473_ok,t139474_ok,t139475_ok,t139476_ok]
  decide +kernel
def t100732 : CertTree := (.dual 10001 [(833,p 0x890628d2c418820c2),(834,p 0x88e628b2c318818c2)] [])
theorem t100732_ok : checkTreeNode 12 85 11 [1,8,0,0,3,0,7,5,10,4,2] [] [] t100732 = true := by
  decide +kernel
def t100731 : CertTree := (.branch false t139469 [(2,t139470),(3,t139471),(8,t139472)])
theorem t100731_ok : checkTreeNode 12 85 11 [1,8,0,0,3,10,7,5,0,4,2] [] [] t100731 = true := by
  dsimp only [t100731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139469_ok,t139470_ok,t139471_ok,t139472_ok]
  decide +kernel
def t100730 : CertTree := (.branch false t139465 [(2,t139466),(5,t139467),(8,t139468)])
theorem t100730_ok : checkTreeNode 12 85 11 [1,8,0,10,3,0,7,5,0,4,2] [] [] t100730 = true := by
  dsimp only [t100730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139465_ok,t139466_ok,t139467_ok,t139468_ok]
  decide +kernel
def t100729 : CertTree := (.branch false t139461 [(3,t139462),(5,t139463),(8,t139464)])
theorem t100729_ok : checkTreeNode 12 85 11 [1,8,10,0,3,0,7,5,0,4,2] [] [] t100729 = true := by
  dsimp only [t100729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139461_ok,t139462_ok,t139463_ok,t139464_ok]
  decide +kernel
def t100728 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t100728_ok : checkTreeNode 12 85 11 [1,8,0,0,3,0,7,5,0,4,2] [10] [] t100728 = true := by
  decide +kernel
def t62989 : CertTree := (.conflictDup 6 8 8 10)
theorem t62989_ok : checkTreeNode 12 85 10 [1,4,0,0,0,3,9,6,7,8,2] [] [] t62989 = true := by
  decide +kernel
def t62988 : CertTree := (.advance 9 11 t100905)
theorem t62988_ok : checkTreeNode 12 85 10 [1,4,0,0,9,3,0,6,7,8,2] [] [] t62988 = true := by
  dsimp only [t62988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100905_ok]
  decide +kernel
def t62987 : CertTree := (.advance 9 11 t100904)
theorem t62987_ok : checkTreeNode 12 85 10 [1,4,0,9,0,3,0,6,7,8,2] [] [] t62987 = true := by
  dsimp only [t62987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100904_ok]
  decide +kernel
def t62986 : CertTree := (.conflictDup 1 3 7 9)
theorem t62986_ok : checkTreeNode 12 85 10 [1,4,9,0,0,3,0,6,7,8,2] [] [] t62986 = true := by
  decide +kernel
def t62985 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t62985_ok : checkTreeNode 12 85 10 [1,4,0,0,0,3,0,6,7,8,2] [9] [] t62985 = true := by
  decide +kernel
def t62984 : CertTree := (.conflictDup 4 6 9 11)
theorem t62984_ok : checkTreeNode 12 85 10 [1,4,0,0,8,3,0,6,7,9,2] [] [] t62984 = true := by
  decide +kernel
def t62983 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t62983_ok : checkTreeNode 12 85 10 [1,4,0,0,8,3,9,6,7,0,2] [] [] t62983 = true := by
  decide +kernel
def t62982 : CertTree := (.branch false t100900 [(2,t100901),(6,t100902),(9,t100903)])
theorem t62982_ok : checkTreeNode 12 85 10 [1,4,0,9,8,3,0,6,7,0,2] [] [] t62982 = true := by
  dsimp only [t62982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100900_ok,t100901_ok,t100902_ok,t100903_ok]
  decide +kernel
def t62981 : CertTree := (.conflictDup 1 3 7 9)
theorem t62981_ok : checkTreeNode 12 85 10 [1,4,9,0,8,3,0,6,7,0,2] [] [] t62981 = true := by
  decide +kernel
def t62980 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t62980_ok : checkTreeNode 12 85 10 [1,4,0,0,8,3,0,6,7,0,2] [9] [] t62980 = true := by
  decide +kernel
def t62979 : CertTree := (.branch false t100896 [(2,t100897),(4,t100898),(6,t100899)])
theorem t62979_ok : checkTreeNode 12 85 10 [1,4,0,8,0,3,0,6,7,9,2] [] [] t62979 = true := by
  dsimp only [t62979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100896_ok,t100897_ok,t100898_ok,t100899_ok]
  decide +kernel
def t62978 : CertTree := (.dual 10002 [(294,p 0x5cb5245a902d472241482c518828c2),(294,p 0x5cb5245a902d472239482c418820c2),(883,p 0x2e5a922d481e314824418820c2)] [])
theorem t62978_ok : checkTreeNode 12 85 10 [1,4,0,8,0,3,9,6,7,0,2] [] [] t62978 = true := by
  decide +kernel
def t62977 : CertTree := (.branch false t100892 [(2,t100893),(6,t100894),(9,t100895)])
theorem t62977_ok : checkTreeNode 12 85 10 [1,4,0,8,9,3,0,6,7,0,2] [] [] t62977 = true := by
  dsimp only [t62977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100892_ok,t100893_ok,t100894_ok,t100895_ok]
  decide +kernel
def t62976 : CertTree := (.conflictDup 1 3 7 9)
theorem t62976_ok : checkTreeNode 12 85 10 [1,4,9,8,0,3,0,6,7,0,2] [] [] t62976 = true := by
  decide +kernel
def t62975 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t62975_ok : checkTreeNode 12 85 10 [1,4,0,8,0,3,0,6,7,0,2] [9] [] t62975 = true := by
  decide +kernel
def t62974 : CertTree := (.advance 5 7 t100891)
theorem t62974_ok : checkTreeNode 12 85 10 [1,4,0,8,0,3,7,6,0,9,2] [] [] t62974 = true := by
  dsimp only [t62974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100891_ok]
  decide +kernel
def t62973 : CertTree := (.dual 10002 [(294,p 0x5cb5245a902d472241482c518828c2),(294,p 0x5cb5245a902d472239482c418820c2),(883,p 0x2e5a922d481e314824418820c2)] [])
theorem t62973_ok : checkTreeNode 12 85 10 [1,4,0,8,0,3,7,6,9,0,2] [] [] t62973 = true := by
  decide +kernel
def t62972 : CertTree := (.dual 9998 [(769,p 0x5d72d2816938b4984a4a3c618830c2),(1154,p 0x5a94)] [])
theorem t62972_ok : checkTreeNode 12 85 10 [1,4,0,8,9,3,7,6,0,0,2] [] [] t62972 = true := by
  decide +kernel
def t62971 : CertTree := (.conflictDup 1 3 6 8)
theorem t62971_ok : checkTreeNode 12 85 10 [1,4,9,8,0,3,7,6,0,0,2] [] [] t62971 = true := by
  decide +kernel
def t62970 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t62970_ok : checkTreeNode 12 85 10 [1,4,0,8,0,3,7,6,0,0,2] [9] [] t62970 = true := by
  decide +kernel
def t62969 : CertTree := (.advance 4 6 t100890)
theorem t62969_ok : checkTreeNode 12 85 10 [1,4,0,0,7,3,0,6,8,9,2] [] [] t62969 = true := by
  dsimp only [t62969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100890_ok]
  decide +kernel
def t62968 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t62968_ok : checkTreeNode 12 85 10 [1,4,0,0,7,3,9,6,8,0,2] [] [] t62968 = true := by
  decide +kernel
def t62967 : CertTree := (.advance 4 6 t100889)
theorem t62967_ok : checkTreeNode 12 85 10 [1,4,0,9,7,3,0,6,8,0,2] [] [] t62967 = true := by
  dsimp only [t62967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100889_ok]
  decide +kernel
def t62966 : CertTree := (.conflictDup 0 3 7 9)
theorem t62966_ok : checkTreeNode 12 85 10 [1,4,9,0,7,3,0,6,8,0,2] [] [] t62966 = true := by
  decide +kernel
def t62965 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t62965_ok : checkTreeNode 12 85 10 [1,4,0,0,7,3,0,6,8,0,2] [9] [] t62965 = true := by
  decide +kernel
def t62964 : CertTree := (.advance 4 6 t100888)
theorem t62964_ok : checkTreeNode 12 85 10 [1,4,0,8,7,3,0,6,0,9,2] [] [] t62964 = true := by
  dsimp only [t62964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100888_ok]
  decide +kernel
def t62963 : CertTree := (.conflictDup 3 5 7 9)
theorem t62963_ok : checkTreeNode 12 85 10 [1,4,0,8,7,3,0,6,9,0,2] [] [] t62963 = true := by
  decide +kernel
def t62962 : CertTree := (.conflictDup 3 5 6 8)
theorem t62962_ok : checkTreeNode 12 85 10 [1,4,0,8,7,3,9,6,0,0,2] [] [] t62962 = true := by
  decide +kernel
def t62961 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t62961_ok : checkTreeNode 12 85 10 [1,4,9,8,7,3,0,6,0,0,2] [] [] t62961 = true := by
  decide +kernel
def t62960 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t62960_ok : checkTreeNode 12 85 10 [1,4,0,8,7,3,0,6,0,0,2] [9] [] t62960 = true := by
  decide +kernel
def t62959 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t62959_ok : checkTreeNode 12 85 10 [1,4,8,0,7,3,0,6,0,9,2] [] [] t62959 = true := by
  decide +kernel
def t62958 : CertTree := (.advance 4 6 t100887)
theorem t62958_ok : checkTreeNode 12 85 10 [1,4,8,0,7,3,0,6,9,0,2] [] [] t62958 = true := by
  dsimp only [t62958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100887_ok]
  decide +kernel
def t62957 : CertTree := (.conflictDup 1 3 5 7)
theorem t62957_ok : checkTreeNode 12 85 10 [1,4,8,0,7,3,9,6,0,0,2] [] [] t62957 = true := by
  decide +kernel
def t62956 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t62956_ok : checkTreeNode 12 85 10 [1,4,8,9,7,3,0,6,0,0,2] [] [] t62956 = true := by
  decide +kernel
def t62955 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t62955_ok : checkTreeNode 12 85 10 [1,4,8,0,7,3,0,6,0,0,2] [9] [] t62955 = true := by
  decide +kernel
def t62954 : CertTree := (.advance 9 11 t100886)
theorem t62954_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,0,6,9,8,2] [] [] t62954 = true := by
  dsimp only [t62954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100886_ok]
  decide +kernel
def t62953 : CertTree := (.advance 9 11 t100885)
theorem t62953_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,9,6,0,8,2] [] [] t62953 = true := by
  dsimp only [t62953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100885_ok]
  decide +kernel
def t62952 : CertTree := (.advance 9 11 t100884)
theorem t62952_ok : checkTreeNode 12 85 10 [1,4,0,7,9,3,0,6,0,8,2] [] [] t62952 = true := by
  dsimp only [t62952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100884_ok]
  decide +kernel
def t62951 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t62951_ok : checkTreeNode 12 85 10 [1,4,9,7,0,3,0,6,0,8,2] [] [] t62951 = true := by
  decide +kernel
def t62950 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t62950_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,0,6,0,8,2] [9] [] t62950 = true := by
  decide +kernel
def t62949 : CertTree := (.branch false t100880 [(2,t100881),(4,t100882),(6,t100883)])
theorem t62949_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,0,6,8,9,2] [] [] t62949 = true := by
  dsimp only [t62949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100880_ok,t100881_ok,t100882_ok,t100883_ok]
  decide +kernel
def t62948 : CertTree := (.dual 10002 [(294,p 0x5cb5245a902d472241482c518828c2),(294,p 0x5cb5245a902d472239482c418820c2),(883,p 0x2e5a922d481e314824418820c2)] [])
theorem t62948_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,9,6,8,0,2] [] [] t62948 = true := by
  decide +kernel
def t62947 : CertTree := (.branch false t100876 [(2,t100877),(6,t100878),(9,t100879)])
theorem t62947_ok : checkTreeNode 12 85 10 [1,4,0,7,9,3,0,6,8,0,2] [] [] t62947 = true := by
  dsimp only [t62947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100876_ok,t100877_ok,t100878_ok,t100879_ok]
  decide +kernel
def t62946 : CertTree := (.conflictDup 0 3 7 9)
theorem t62946_ok : checkTreeNode 12 85 10 [1,4,9,7,0,3,0,6,8,0,2] [] [] t62946 = true := by
  decide +kernel
def t62945 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t62945_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,0,6,8,0,2] [9] [] t62945 = true := by
  decide +kernel
def t62944 : CertTree := (.conflictDup 5 7 9 11)
theorem t62944_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,8,6,0,9,2] [] [] t62944 = true := by
  decide +kernel
def t62943 : CertTree := (.dual 10002 [(294,p 0x5cb5245a902d472241482c518828c2),(294,p 0x5cb5245a902d472239482c418820c2),(883,p 0x2e5a922d481e314824418820c2)] [])
theorem t62943_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,8,6,9,0,2] [] [] t62943 = true := by
  decide +kernel
def t62942 : CertTree := (.dual 9998 [(769,p 0x5d72d2816938b4984a4a3c618830c2),(1154,p 0x5a94)] [])
theorem t62942_ok : checkTreeNode 12 85 10 [1,4,0,7,9,3,8,6,0,0,2] [] [] t62942 = true := by
  decide +kernel
def t62941 : CertTree := (.conflictDup 0 3 6 8)
theorem t62941_ok : checkTreeNode 12 85 10 [1,4,9,7,0,3,8,6,0,0,2] [] [] t62941 = true := by
  decide +kernel
def t62940 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t62940_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,8,6,0,0,2] [9] [] t62940 = true := by
  decide +kernel
def t62939 : CertTree := (.conflictDup 4 6 9 11)
theorem t62939_ok : checkTreeNode 12 85 10 [1,4,0,7,8,3,0,6,0,9,2] [] [] t62939 = true := by
  decide +kernel
def t62938 : CertTree := (.conflictDup 3 5 7 9)
theorem t62938_ok : checkTreeNode 12 85 10 [1,4,0,7,8,3,0,6,9,0,2] [] [] t62938 = true := by
  decide +kernel
def t62937 : CertTree := (.conflictDup 3 5 6 8)
theorem t62937_ok : checkTreeNode 12 85 10 [1,4,0,7,8,3,9,6,0,0,2] [] [] t62937 = true := by
  decide +kernel
def t62936 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t62936_ok : checkTreeNode 12 85 10 [1,4,9,7,8,3,0,6,0,0,2] [] [] t62936 = true := by
  decide +kernel
def t62935 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t62935_ok : checkTreeNode 12 85 10 [1,4,0,7,8,3,0,6,0,0,2] [9] [] t62935 = true := by
  decide +kernel
def t62934 : CertTree := (.dual 2 [(1,p 0x3c73986922106)] [])
theorem t62934_ok : checkTreeNode 12 85 10 [1,4,7,0,0,3,0,6,9,8,2] [] [] t62934 = true := by
  decide +kernel
def t62933 : CertTree := (.conflictDup 0 3 5 7)
theorem t62933_ok : checkTreeNode 12 85 10 [1,4,7,0,0,3,9,6,0,8,2] [] [] t62933 = true := by
  decide +kernel
def t62932 : CertTree := (.conflictDup 0 3 4 6)
theorem t62932_ok : checkTreeNode 12 85 10 [1,4,7,0,9,3,0,6,0,8,2] [] [] t62932 = true := by
  decide +kernel
def t62931 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t62931_ok : checkTreeNode 12 85 10 [1,4,7,9,0,3,0,6,0,8,2] [] [] t62931 = true := by
  decide +kernel
def t62930 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t62930_ok : checkTreeNode 12 85 10 [1,4,7,0,0,3,0,6,0,8,2] [9] [] t62930 = true := by
  decide +kernel
def t62929 : CertTree := (.conflictDup 1 3 9 11)
theorem t62929_ok : checkTreeNode 12 85 10 [1,4,7,0,0,3,0,6,8,9,2] [] [] t62929 = true := by
  decide +kernel
def t62928 : CertTree := (.conflictDup 0 3 5 7)
theorem t62928_ok : checkTreeNode 12 85 10 [1,4,7,0,0,3,9,6,8,0,2] [] [] t62928 = true := by
  decide +kernel
def t62927 : CertTree := (.conflictDup 0 3 4 6)
theorem t62927_ok : checkTreeNode 12 85 10 [1,4,7,0,9,3,0,6,8,0,2] [] [] t62927 = true := by
  decide +kernel
def t62926 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t62926_ok : checkTreeNode 12 85 10 [1,4,7,9,0,3,0,6,8,0,2] [] [] t62926 = true := by
  decide +kernel
def t62925 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t62925_ok : checkTreeNode 12 85 10 [1,4,7,0,0,3,0,6,8,0,2] [9] [] t62925 = true := by
  decide +kernel
def t62826 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t62826_ok : checkTreeNode 12 85 10 [1,0,8,0,3,0,7,5,9,4,2] [] [] t62826 = true := by
  decide +kernel
def t62825 : CertTree := (.conflictDup 4 6 6 8)
theorem t62825_ok : checkTreeNode 12 85 10 [1,0,8,0,3,9,7,5,0,4,2] [] [] t62825 = true := by
  decide +kernel
def t62824 : CertTree := (.conflictDup 3 5 6 8)
theorem t62824_ok : checkTreeNode 12 85 10 [1,0,8,9,3,0,7,5,0,4,2] [] [] t62824 = true := by
  decide +kernel
def t62823 : CertTree := (.advance 0 2 t100733)
theorem t62823_ok : checkTreeNode 12 85 10 [1,9,8,0,3,0,7,5,0,4,2] [] [] t62823 = true := by
  dsimp only [t62823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100733_ok]
  decide +kernel
def t62822 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t62822_ok : checkTreeNode 12 85 10 [1,0,8,0,3,0,7,5,0,4,2] [9] [] t62822 = true := by
  decide +kernel
def t62821 : CertTree := (.branch false t100728 [(2,t100729),(3,t100730),(5,t100731),(8,t100732)])
theorem t62821_ok : checkTreeNode 12 85 10 [1,8,0,0,3,0,7,5,0,4,2] [] [] t62821 = true := by
  dsimp only [t62821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100728_ok,t100729_ok,t100730_ok,t100731_ok,t100732_ok]
  decide +kernel
def t33616 : CertTree := (.branch false t62985 [(2,t62986),(3,t62987),(4,t62988),(6,t62989)])
theorem t33616_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,0,6,7,8,2] [] [] t33616 = true := by
  dsimp only [t33616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62985_ok,t62986_ok,t62987_ok,t62988_ok,t62989_ok]
  decide +kernel
def t33615 : CertTree := (.dual 6 [(1,p 0x5cb5245a9044d24418820c2)] [])
theorem t33615_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,8,6,7,0,2] [] [] t33615 = true := by
  decide +kernel
def t33614 : CertTree := (.branch false t62980 [(2,t62981),(3,t62982),(6,t62983),(9,t62984)])
theorem t33614_ok : checkTreeNode 12 85 9 [1,4,0,0,8,3,0,6,7,0,2] [] [] t33614 = true := by
  dsimp only [t33614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62980_ok,t62981_ok,t62982_ok,t62983_ok,t62984_ok]
  decide +kernel
def t33613 : CertTree := (.branch false t62975 [(2,t62976),(4,t62977),(6,t62978),(9,t62979)])
theorem t33613_ok : checkTreeNode 12 85 9 [1,4,0,8,0,3,0,6,7,0,2] [] [] t33613 = true := by
  dsimp only [t33613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62975_ok,t62976_ok,t62977_ok,t62978_ok,t62979_ok]
  decide +kernel
def t33612 : CertTree := (.conflictDup 0 3 7 9)
theorem t33612_ok : checkTreeNode 12 85 9 [1,4,8,0,0,3,0,6,7,0,2] [] [] t33612 = true := by
  decide +kernel
def t33611 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t33611_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,0,6,7,0,2] [8] [] t33611 = true := by
  decide +kernel
def t33610 : CertTree := (.conflictDup 5 7 9 11)
theorem t33610_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,7,6,0,8,2] [] [] t33610 = true := by
  decide +kernel
def t33609 : CertTree := (.dual 6 [(1,p 0x5cb5245a9044d24418820c2)] [])
theorem t33609_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,7,6,8,0,2] [] [] t33609 = true := by
  decide +kernel
def t33608 : CertTree := (.dual 9997 [(526,p 0x175cb4a05a4e2d261692913c618830c2),(1053,p 0x2e992940b1c318818c2)] [])
theorem t33608_ok : checkTreeNode 12 85 9 [1,4,0,0,8,3,7,6,0,0,2] [] [] t33608 = true := by
  decide +kernel
def t33607 : CertTree := (.branch false t62970 [(2,t62971),(4,t62972),(8,t62973),(9,t62974)])
theorem t33607_ok : checkTreeNode 12 85 9 [1,4,0,8,0,3,7,6,0,0,2] [] [] t33607 = true := by
  dsimp only [t33607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62970_ok,t62971_ok,t62972_ok,t62973_ok,t62974_ok]
  decide +kernel
def t33606 : CertTree := (.conflictDup 0 3 6 8)
theorem t33606_ok : checkTreeNode 12 85 9 [1,4,8,0,0,3,7,6,0,0,2] [] [] t33606 = true := by
  decide +kernel
def t33605 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t33605_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,7,6,0,0,2] [8] [] t33605 = true := by
  decide +kernel
def t33604 : CertTree := (.conflictDup 4 6 9 11)
theorem t33604_ok : checkTreeNode 12 85 9 [1,4,0,0,7,3,0,6,0,8,2] [] [] t33604 = true := by
  decide +kernel
def t33603 : CertTree := (.branch false t62965 [(2,t62966),(3,t62967),(6,t62968),(9,t62969)])
theorem t33603_ok : checkTreeNode 12 85 9 [1,4,0,0,7,3,0,6,8,0,2] [] [] t33603 = true := by
  dsimp only [t33603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62965_ok,t62966_ok,t62967_ok,t62968_ok,t62969_ok]
  decide +kernel
def t33602 : CertTree := (.dual 9997 [(526,p 0x175cb4a05a4e2d261692913c618830c2),(1053,p 0x2e992940b1c318818c2)] [])
theorem t33602_ok : checkTreeNode 12 85 9 [1,4,0,0,7,3,8,6,0,0,2] [] [] t33602 = true := by
  decide +kernel
def t33601 : CertTree := (.branch false t62960 [(2,t62961),(6,t62962),(8,t62963),(9,t62964)])
theorem t33601_ok : checkTreeNode 12 85 9 [1,4,0,8,7,3,0,6,0,0,2] [] [] t33601 = true := by
  dsimp only [t33601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62960_ok,t62961_ok,t62962_ok,t62963_ok,t62964_ok]
  decide +kernel
def t33600 : CertTree := (.branch false t62955 [(3,t62956),(6,t62957),(8,t62958),(9,t62959)])
theorem t33600_ok : checkTreeNode 12 85 9 [1,4,8,0,7,3,0,6,0,0,2] [] [] t33600 = true := by
  dsimp only [t33600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62955_ok,t62956_ok,t62957_ok,t62958_ok,t62959_ok]
  decide +kernel
def t33599 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t33599_ok : checkTreeNode 12 85 9 [1,4,0,0,7,3,0,6,0,0,2] [8] [] t33599 = true := by
  decide +kernel
def t33598 : CertTree := (.branch false t62950 [(2,t62951),(4,t62952),(6,t62953),(8,t62954)])
theorem t33598_ok : checkTreeNode 12 85 9 [1,4,0,7,0,3,0,6,0,8,2] [] [] t33598 = true := by
  dsimp only [t33598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62950_ok,t62951_ok,t62952_ok,t62953_ok,t62954_ok]
  decide +kernel
def t33597 : CertTree := (.branch false t62945 [(2,t62946),(4,t62947),(6,t62948),(9,t62949)])
theorem t33597_ok : checkTreeNode 12 85 9 [1,4,0,7,0,3,0,6,8,0,2] [] [] t33597 = true := by
  dsimp only [t33597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62945_ok,t62946_ok,t62947_ok,t62948_ok,t62949_ok]
  decide +kernel
def t33596 : CertTree := (.branch false t62940 [(2,t62941),(4,t62942),(8,t62943),(9,t62944)])
theorem t33596_ok : checkTreeNode 12 85 9 [1,4,0,7,0,3,8,6,0,0,2] [] [] t33596 = true := by
  dsimp only [t33596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62940_ok,t62941_ok,t62942_ok,t62943_ok,t62944_ok]
  decide +kernel
def t33595 : CertTree := (.branch false t62935 [(2,t62936),(6,t62937),(8,t62938),(9,t62939)])
theorem t33595_ok : checkTreeNode 12 85 9 [1,4,0,7,8,3,0,6,0,0,2] [] [] t33595 = true := by
  dsimp only [t33595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62935_ok,t62936_ok,t62937_ok,t62938_ok,t62939_ok]
  decide +kernel
def t33594 : CertTree := (.dual 4 [(1,p 0x2eb92941120e61a3148)] [])
theorem t33594_ok : checkTreeNode 12 85 9 [1,4,8,7,0,3,0,6,0,0,2] [] [] t33594 = true := by
  decide +kernel
def t33593 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t33593_ok : checkTreeNode 12 85 9 [1,4,0,7,0,3,0,6,0,0,2] [8] [] t33593 = true := by
  decide +kernel
def t33592 : CertTree := (.branch false t62930 [(3,t62931),(4,t62932),(6,t62933),(8,t62934)])
theorem t33592_ok : checkTreeNode 12 85 9 [1,4,7,0,0,3,0,6,0,8,2] [] [] t33592 = true := by
  dsimp only [t33592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62930_ok,t62931_ok,t62932_ok,t62933_ok,t62934_ok]
  decide +kernel
def t33591 : CertTree := (.branch false t62925 [(3,t62926),(4,t62927),(6,t62928),(9,t62929)])
theorem t33591_ok : checkTreeNode 12 85 9 [1,4,7,0,0,3,0,6,8,0,2] [] [] t33591 = true := by
  dsimp only [t33591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62925_ok,t62926_ok,t62927_ok,t62928_ok,t62929_ok]
  decide +kernel
def t33590 : CertTree := (.conflictDup 1 3 5 7)
theorem t33590_ok : checkTreeNode 12 85 9 [1,4,7,0,0,3,8,6,0,0,2] [] [] t33590 = true := by
  decide +kernel
def t33589 : CertTree := (.conflictDup 1 3 4 6)
theorem t33589_ok : checkTreeNode 12 85 9 [1,4,7,0,8,3,0,6,0,0,2] [] [] t33589 = true := by
  decide +kernel
def t33588 : CertTree := (.dual 4 [(1,p 0x2eb92941120e61a3148)] [])
theorem t33588_ok : checkTreeNode 12 85 9 [1,4,7,8,0,3,0,6,0,0,2] [] [] t33588 = true := by
  decide +kernel
def t33587 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t33587_ok : checkTreeNode 12 85 9 [1,4,7,0,0,3,0,6,0,0,2] [8] [] t33587 = true := by
  decide +kernel
def t33484 : CertTree := (.conflictDup 6 8 8 10)
theorem t33484_ok : checkTreeNode 12 85 9 [1,0,0,0,3,0,7,5,8,4,2] [] [] t33484 = true := by
  decide +kernel
def t33483 : CertTree := (.dual 10005 [(667,p 0xb96940b49c5a4c2d252279a3082),(1333,p 0x38a1082),(333,p 0xa1082)] [])
theorem t33483_ok : checkTreeNode 12 85 9 [1,0,0,0,3,8,7,5,0,4,2] [] [] t33483 = true := by
  decide +kernel
def t33482 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t33482_ok : checkTreeNode 12 85 9 [1,0,0,8,3,0,7,5,0,4,2] [] [] t33482 = true := by
  decide +kernel
def t33481 : CertTree := (.branch false t62822 [(1,t62823),(3,t62824),(5,t62825),(8,t62826)])
theorem t33481_ok : checkTreeNode 12 85 9 [1,0,8,0,3,0,7,5,0,4,2] [] [] t33481 = true := by
  dsimp only [t33481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62822_ok,t62823_ok,t62824_ok,t62825_ok,t62826_ok]
  decide +kernel
def t33480 : CertTree := (.advance 0 2 t62821)
theorem t33480_ok : checkTreeNode 12 85 9 [1,8,0,0,3,0,7,5,0,4,2] [] [] t33480 = true := by
  dsimp only [t33480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62821_ok]
  decide +kernel
def t33479 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t33479_ok : checkTreeNode 12 85 9 [1,0,0,0,3,0,7,5,0,4,2] [8] [] t33479 = true := by
  decide +kernel
def t16870 : CertTree := (.branch false t33611 [(2,t33612),(3,t33613),(4,t33614),(6,t33615),(9,t33616)])
theorem t16870_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,0,6,7,0,2] [] [] t16870 = true := by
  dsimp only [t16870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33611_ok,t33612_ok,t33613_ok,t33614_ok,t33615_ok,t33616_ok]
  decide +kernel
def t16869 : CertTree := (.branch false t33605 [(2,t33606),(3,t33607),(4,t33608),(8,t33609),(9,t33610)])
theorem t16869_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,7,6,0,0,2] [] [] t16869 = true := by
  dsimp only [t16869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33605_ok,t33606_ok,t33607_ok,t33608_ok,t33609_ok,t33610_ok]
  decide +kernel
def t16868 : CertTree := (.branch false t33599 [(2,t33600),(3,t33601),(6,t33602),(8,t33603),(9,t33604)])
theorem t16868_ok : checkTreeNode 12 85 8 [1,4,0,0,7,3,0,6,0,0,2] [] [] t16868 = true := by
  dsimp only [t16868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33599_ok,t33600_ok,t33601_ok,t33602_ok,t33603_ok,t33604_ok]
  decide +kernel
def t16867 : CertTree := (.branch false t33593 [(2,t33594),(4,t33595),(6,t33596),(8,t33597),(9,t33598)])
theorem t16867_ok : checkTreeNode 12 85 8 [1,4,0,7,0,3,0,6,0,0,2] [] [] t16867 = true := by
  dsimp only [t16867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33593_ok,t33594_ok,t33595_ok,t33596_ok,t33597_ok,t33598_ok]
  decide +kernel
def t16866 : CertTree := (.branch false t33587 [(3,t33588),(4,t33589),(6,t33590),(8,t33591),(9,t33592)])
theorem t16866_ok : checkTreeNode 12 85 8 [1,4,7,0,0,3,0,6,0,0,2] [] [] t16866 = true := by
  dsimp only [t16866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33587_ok,t33588_ok,t33589_ok,t33590_ok,t33591_ok,t33592_ok]
  decide +kernel
def t16865 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t16865_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,0,6,0,0,2] [7] [] t16865 = true := by
  decide +kernel
def t16829 : CertTree := (.dual 2 [(1,p 0x44d18c51638a1082)] [])
theorem t16829_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,0,5,7,4,2] [] [] t16829 = true := by
  decide +kernel
def t16828 : CertTree := (.branch false t33479 [(1,t33480),(2,t33481),(3,t33482),(5,t33483),(8,t33484)])
theorem t16828_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,7,5,0,4,2] [] [] t16828 = true := by
  dsimp only [t16828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33479_ok,t33480_ok,t33481_ok,t33482_ok,t33483_ok,t33484_ok]
  decide +kernel
end Pure12L85
