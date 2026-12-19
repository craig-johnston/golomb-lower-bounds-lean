import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210101 : CertTree := (.conflictDup 5 7 8 10)
theorem t210101_ok : checkTreeNode 12 85 16 [2,9,1,0,5,13,6,8,15,4,3] [] [] t210101 = true := by
  decide +kernel
def t210100 : CertTree := (.conflictDup 0 4 5 8)
theorem t210100_ok : checkTreeNode 12 85 16 [2,9,1,15,5,13,6,8,0,4,3] [] [] t210100 = true := by
  decide +kernel
def t210099 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210099_ok : checkTreeNode 12 85 16 [2,9,1,0,5,13,6,8,0,4,3] [15] [] t210099 = true := by
  decide +kernel
def t207668 : CertTree := (.branch false t210099 [(3,t210100),(8,t210101)])
theorem t207668_ok : checkTreeNode 12 85 15 [2,9,1,0,5,13,6,8,0,4,3] [] [] t207668 = true := by
  dsimp only [t207668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210099_ok,t210100_ok,t210101_ok]
  decide +kernel
def t200859 : CertTree := (.dual 8 [(1,p 0x44831458a41852082902),(2,p 0x318c)] [])
theorem t200859_ok : checkTreeNode 12 85 14 [2,9,1,0,5,0,6,8,13,4,3] [] [] t200859 = true := by
  decide +kernel
def t200858 : CertTree := (.advance 6 8 t207668)
theorem t200858_ok : checkTreeNode 12 85 14 [2,9,1,0,5,13,6,8,0,4,3] [] [] t200858 = true := by
  dsimp only [t200858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207668_ok]
  decide +kernel
def t200857 : CertTree := (.conflictDup 2 4 6 8)
theorem t200857_ok : checkTreeNode 12 85 14 [2,9,1,13,5,0,6,8,0,4,3] [] [] t200857 = true := by
  decide +kernel
def t200856 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t200856_ok : checkTreeNode 12 85 14 [2,9,1,0,5,0,6,8,0,4,3] [13] [] t200856 = true := by
  decide +kernel
def t199250 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t199250_ok : checkTreeNode 12 85 14 [3,1,10,0,9,7,12,5,13,2,6] [] [] t199250 = true := by
  decide +kernel
def t199249 : CertTree := (.conflictDup 1 4 5 8)
theorem t199249_ok : checkTreeNode 12 85 14 [3,1,10,13,9,7,12,5,0,2,6] [] [] t199249 = true := by
  decide +kernel
def t199248 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t199248_ok : checkTreeNode 12 85 14 [3,1,10,0,9,7,12,5,0,2,6] [13] [] t199248 = true := by
  decide +kernel
def t184956 : CertTree := (.branch false t200856 [(3,t200857),(5,t200858),(8,t200859)])
theorem t184956_ok : checkTreeNode 12 85 13 [2,9,1,0,5,0,6,8,0,4,3] [] [] t184956 = true := by
  dsimp only [t184956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200856_ok,t200857_ok,t200858_ok,t200859_ok]
  decide +kernel
def t181383 : CertTree := (.conflictDup 3 5 8 11)
theorem t181383_ok : checkTreeNode 12 85 13 [3,1,0,11,9,7,10,5,12,2,6] [] [] t181383 = true := by
  decide +kernel
def t181382 : CertTree := (.conflictDup 0 3 4 6)
theorem t181382_ok : checkTreeNode 12 85 13 [3,1,12,11,9,7,10,5,0,2,6] [] [] t181382 = true := by
  decide +kernel
def t181381 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181381_ok : checkTreeNode 12 85 13 [3,1,0,11,9,7,10,5,0,2,6] [12] [] t181381 = true := by
  decide +kernel
def t181380 : CertTree := (.conflictDup 0 3 8 10)
theorem t181380_ok : checkTreeNode 12 85 13 [3,1,10,0,9,7,0,5,12,2,6] [] [] t181380 = true := by
  decide +kernel
def t181379 : CertTree := (.branch false t199248 [(3,t199249),(8,t199250)])
theorem t181379_ok : checkTreeNode 12 85 13 [3,1,10,0,9,7,12,5,0,2,6] [] [] t181379 = true := by
  dsimp only [t181379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199248_ok,t199249_ok,t199250_ok]
  decide +kernel
def t181378 : CertTree := (.dual 6 [(1,p 0x2e5a5044839839ca)] [])
theorem t181378_ok : checkTreeNode 12 85 13 [3,1,10,12,9,7,0,5,0,2,6] [] [] t181378 = true := by
  decide +kernel
def t181377 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t181377_ok : checkTreeNode 12 85 13 [3,1,10,0,9,7,0,5,0,2,6] [12] [] t181377 = true := by
  decide +kernel
def t181376 : CertTree := (.conflictDup 3 5 8 11)
theorem t181376_ok : checkTreeNode 12 85 13 [3,1,0,9,11,7,10,5,12,2,6] [] [] t181376 = true := by
  decide +kernel
def t181375 : CertTree := (.conflictDup 1 4 5 8)
theorem t181375_ok : checkTreeNode 12 85 13 [3,1,12,9,11,7,10,5,0,2,6] [] [] t181375 = true := by
  decide +kernel
def t181374 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181374_ok : checkTreeNode 12 85 13 [3,1,0,9,11,7,10,5,0,2,6] [12] [] t181374 = true := by
  decide +kernel
def t181373 : CertTree := (.conflictDup 3 5 7 10)
theorem t181373_ok : checkTreeNode 12 85 13 [3,1,0,9,10,7,11,5,12,2,6] [] [] t181373 = true := by
  decide +kernel
def t181372 : CertTree := (.conflictDup 0 3 6 8)
theorem t181372_ok : checkTreeNode 12 85 13 [3,1,12,9,10,7,11,5,0,2,6] [] [] t181372 = true := by
  decide +kernel
def t181371 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181371_ok : checkTreeNode 12 85 13 [3,1,0,9,10,7,11,5,0,2,6] [12] [] t181371 = true := by
  decide +kernel
def t155794 : CertTree := (.advance 0 3 t184956)
theorem t155794_ok : checkTreeNode 12 85 12 [2,9,1,0,5,0,6,8,0,4,3] [] [] t155794 = true := by
  dsimp only [t155794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184956_ok]
  decide +kernel
def t150606 : CertTree := (.conflictDup 5 7 7 9)
theorem t150606_ok : checkTreeNode 12 85 12 [3,1,0,0,10,7,9,5,11,2,6] [] [] t150606 = true := by
  decide +kernel
def t150605 : CertTree := (.conflictDup 3 5 5 8)
theorem t150605_ok : checkTreeNode 12 85 12 [3,1,0,11,10,7,9,5,0,2,6] [] [] t150605 = true := by
  decide +kernel
def t150604 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t150604_ok : checkTreeNode 12 85 12 [3,1,11,0,10,7,9,5,0,2,6] [] [] t150604 = true := by
  decide +kernel
def t150603 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150603_ok : checkTreeNode 12 85 12 [3,1,0,0,10,7,9,5,0,2,6] [11] [] t150603 = true := by
  decide +kernel
def t150602 : CertTree := (.conflictDup 5 7 7 9)
theorem t150602_ok : checkTreeNode 12 85 12 [3,1,0,10,0,7,9,5,11,2,6] [] [] t150602 = true := by
  decide +kernel
def t150601 : CertTree := (.conflictDup 3 5 5 8)
theorem t150601_ok : checkTreeNode 12 85 12 [3,1,0,10,11,7,9,5,0,2,6] [] [] t150601 = true := by
  decide +kernel
def t150600 : CertTree := (.conflictDup 2 4 5 8)
theorem t150600_ok : checkTreeNode 12 85 12 [3,1,11,10,0,7,9,5,0,2,6] [] [] t150600 = true := by
  decide +kernel
def t150599 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150599_ok : checkTreeNode 12 85 12 [3,1,0,10,0,7,9,5,0,2,6] [11] [] t150599 = true := by
  decide +kernel
def t150598 : CertTree := (.conflictDup 4 6 7 9)
theorem t150598_ok : checkTreeNode 12 85 12 [3,1,0,0,9,7,10,5,11,2,6] [] [] t150598 = true := by
  decide +kernel
def t150597 : CertTree := (.branch false t181381 [(2,t181382),(8,t181383)])
theorem t150597_ok : checkTreeNode 12 85 12 [3,1,0,11,9,7,10,5,0,2,6] [] [] t150597 = true := by
  dsimp only [t150597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181381_ok,t181382_ok,t181383_ok]
  decide +kernel
def t150596 : CertTree := (.conflictDup 0 3 6 8)
theorem t150596_ok : checkTreeNode 12 85 12 [3,1,11,0,9,7,10,5,0,2,6] [] [] t150596 = true := by
  decide +kernel
def t150595 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150595_ok : checkTreeNode 12 85 12 [3,1,0,0,9,7,10,5,0,2,6] [11] [] t150595 = true := by
  decide +kernel
def t150594 : CertTree := (.conflictDup 3 5 8 11)
theorem t150594_ok : checkTreeNode 12 85 12 [3,1,0,10,9,7,0,5,11,2,6] [] [] t150594 = true := by
  decide +kernel
def t150593 : CertTree := (.conflictDup 4 6 6 8)
theorem t150593_ok : checkTreeNode 12 85 12 [3,1,0,10,9,7,11,5,0,2,6] [] [] t150593 = true := by
  decide +kernel
def t150592 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t150592_ok : checkTreeNode 12 85 12 [3,1,11,10,9,7,0,5,0,2,6] [] [] t150592 = true := by
  decide +kernel
def t150591 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150591_ok : checkTreeNode 12 85 12 [3,1,0,10,9,7,0,5,0,2,6] [11] [] t150591 = true := by
  decide +kernel
def t150590 : CertTree := (.branch false t181377 [(3,t181378),(6,t181379),(8,t181380)])
theorem t150590_ok : checkTreeNode 12 85 12 [3,1,10,0,9,7,0,5,0,2,6] [] [] t150590 = true := by
  dsimp only [t150590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181377_ok,t181378_ok,t181379_ok,t181380_ok]
  decide +kernel
def t150589 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t150589_ok : checkTreeNode 12 85 12 [3,1,0,9,0,7,10,5,11,2,6] [] [] t150589 = true := by
  decide +kernel
def t150588 : CertTree := (.branch false t181374 [(2,t181375),(8,t181376)])
theorem t150588_ok : checkTreeNode 12 85 12 [3,1,0,9,11,7,10,5,0,2,6] [] [] t150588 = true := by
  dsimp only [t150588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181374_ok,t181375_ok,t181376_ok]
  decide +kernel
def t150587 : CertTree := (.conflictDup 0 3 6 8)
theorem t150587_ok : checkTreeNode 12 85 12 [3,1,11,9,0,7,10,5,0,2,6] [] [] t150587 = true := by
  decide +kernel
def t150586 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150586_ok : checkTreeNode 12 85 12 [3,1,0,9,0,7,10,5,0,2,6] [11] [] t150586 = true := by
  decide +kernel
def t150585 : CertTree := (.conflictDup 3 5 8 11)
theorem t150585_ok : checkTreeNode 12 85 12 [3,1,0,9,10,7,0,5,11,2,6] [] [] t150585 = true := by
  decide +kernel
def t150584 : CertTree := (.branch false t181371 [(2,t181372),(8,t181373)])
theorem t150584_ok : checkTreeNode 12 85 12 [3,1,0,9,10,7,11,5,0,2,6] [] [] t150584 = true := by
  dsimp only [t150584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181371_ok,t181372_ok,t181373_ok]
  decide +kernel
def t150583 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t150583_ok : checkTreeNode 12 85 12 [3,1,11,9,10,7,0,5,0,2,6] [] [] t150583 = true := by
  decide +kernel
def t150582 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150582_ok : checkTreeNode 12 85 12 [3,1,0,9,10,7,0,5,0,2,6] [11] [] t150582 = true := by
  decide +kernel
def t115702 : CertTree := (.conflictDup 5 7 8 11)
theorem t115702_ok : checkTreeNode 12 85 11 [2,0,1,0,5,8,9,6,10,4,3] [] [] t115702 = true := by
  decide +kernel
def t115701 : CertTree := (.conflictDup 3 5 6 8)
theorem t115701_ok : checkTreeNode 12 85 11 [2,0,1,10,5,8,9,6,0,4,3] [] [] t115701 = true := by
  decide +kernel
def t115700 : CertTree := (.conflictDup 0 3 4 6)
theorem t115700_ok : checkTreeNode 12 85 11 [2,10,1,0,5,8,9,6,0,4,3] [] [] t115700 = true := by
  decide +kernel
def t115699 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115699_ok : checkTreeNode 12 85 11 [2,0,1,0,5,8,9,6,0,4,3] [10] [] t115699 = true := by
  decide +kernel
def t115698 : CertTree := (.advance 0 2 t155794)
theorem t115698_ok : checkTreeNode 12 85 11 [2,9,1,0,5,0,6,8,0,4,3] [] [] t115698 = true := by
  dsimp only [t115698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155794_ok]
  decide +kernel
def t115697 : CertTree := (.conflictDup 5 7 8 10)
theorem t115697_ok : checkTreeNode 12 85 11 [2,0,1,0,5,8,6,9,10,4,3] [] [] t115697 = true := by
  decide +kernel
def t115696 : CertTree := (.conflictDup 3 5 6 8)
theorem t115696_ok : checkTreeNode 12 85 11 [2,0,1,10,5,8,6,9,0,4,3] [] [] t115696 = true := by
  decide +kernel
def t115695 : CertTree := (.conflictDup 0 3 4 6)
theorem t115695_ok : checkTreeNode 12 85 11 [2,10,1,0,5,8,6,9,0,4,3] [] [] t115695 = true := by
  decide +kernel
def t115694 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115694_ok : checkTreeNode 12 85 11 [2,0,1,0,5,8,6,9,0,4,3] [10] [] t115694 = true := by
  decide +kernel
def t115693 : CertTree := (.conflictDup 6 8 8 11)
theorem t115693_ok : checkTreeNode 12 85 11 [2,0,1,0,5,6,9,8,10,4,3] [] [] t115693 = true := by
  decide +kernel
def t115692 : CertTree := (.conflictDup 3 5 5 7)
theorem t115692_ok : checkTreeNode 12 85 11 [2,0,1,10,5,6,9,8,0,4,3] [] [] t115692 = true := by
  decide +kernel
def t115691 : CertTree := (.conflictDup 1 3 4 6)
theorem t115691_ok : checkTreeNode 12 85 11 [2,10,1,0,5,6,9,8,0,4,3] [] [] t115691 = true := by
  decide +kernel
def t115690 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115690_ok : checkTreeNode 12 85 11 [2,0,1,0,5,6,9,8,0,4,3] [10] [] t115690 = true := by
  decide +kernel
def t115689 : CertTree := (.conflictDup 6 8 8 11)
theorem t115689_ok : checkTreeNode 12 85 11 [2,0,1,0,5,6,8,9,10,4,3] [] [] t115689 = true := by
  decide +kernel
def t115688 : CertTree := (.conflictDup 2 4 4 6)
theorem t115688_ok : checkTreeNode 12 85 11 [2,0,1,10,5,6,8,9,0,4,3] [] [] t115688 = true := by
  decide +kernel
def t115687 : CertTree := (.conflictDup 1 3 4 6)
theorem t115687_ok : checkTreeNode 12 85 11 [2,10,1,0,5,6,8,9,0,4,3] [] [] t115687 = true := by
  decide +kernel
def t115686 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115686_ok : checkTreeNode 12 85 11 [2,0,1,0,5,6,8,9,0,4,3] [10] [] t115686 = true := by
  decide +kernel
def t111113 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t111113_ok : checkTreeNode 12 85 11 [3,1,0,0,0,7,9,5,10,2,6] [] [] t111113 = true := by
  decide +kernel
def t111112 : CertTree := (.branch false t150603 [(2,t150604),(3,t150605),(8,t150606)])
theorem t111112_ok : checkTreeNode 12 85 11 [3,1,0,0,10,7,9,5,0,2,6] [] [] t111112 = true := by
  dsimp only [t111112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150603_ok,t150604_ok,t150605_ok,t150606_ok]
  decide +kernel
def t111111 : CertTree := (.branch false t150599 [(2,t150600),(4,t150601),(8,t150602)])
theorem t111111_ok : checkTreeNode 12 85 11 [3,1,0,10,0,7,9,5,0,2,6] [] [] t111111 = true := by
  dsimp only [t111111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150599_ok,t150600_ok,t150601_ok,t150602_ok]
  decide +kernel
def t111110 : CertTree := (.conflictDup 0 3 6 8)
theorem t111110_ok : checkTreeNode 12 85 11 [3,1,10,0,0,7,9,5,0,2,6] [] [] t111110 = true := by
  decide +kernel
def t111109 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t111109_ok : checkTreeNode 12 85 11 [3,1,0,0,0,7,9,5,0,2,6] [10] [] t111109 = true := by
  decide +kernel
def t111108 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t111108_ok : checkTreeNode 12 85 11 [3,1,0,0,9,7,0,5,10,2,6] [] [] t111108 = true := by
  decide +kernel
def t111107 : CertTree := (.branch false t150595 [(2,t150596),(3,t150597),(8,t150598)])
theorem t111107_ok : checkTreeNode 12 85 11 [3,1,0,0,9,7,10,5,0,2,6] [] [] t111107 = true := by
  dsimp only [t111107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150595_ok,t150596_ok,t150597_ok,t150598_ok]
  decide +kernel
def t111106 : CertTree := (.branch false t150591 [(2,t150592),(6,t150593),(8,t150594)])
theorem t111106_ok : checkTreeNode 12 85 11 [3,1,0,10,9,7,0,5,0,2,6] [] [] t111106 = true := by
  dsimp only [t111106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150591_ok,t150592_ok,t150593_ok,t150594_ok]
  decide +kernel
def t111105 : CertTree := (.advance 1 3 t150590)
theorem t111105_ok : checkTreeNode 12 85 11 [3,1,10,0,9,7,0,5,0,2,6] [] [] t111105 = true := by
  dsimp only [t111105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150590_ok]
  decide +kernel
def t111104 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t111104_ok : checkTreeNode 12 85 11 [3,1,0,0,9,7,0,5,0,2,6] [10] [] t111104 = true := by
  decide +kernel
def t111103 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t111103_ok : checkTreeNode 12 85 11 [3,1,0,9,0,7,0,5,10,2,6] [] [] t111103 = true := by
  decide +kernel
def t111102 : CertTree := (.branch false t150586 [(2,t150587),(4,t150588),(8,t150589)])
theorem t111102_ok : checkTreeNode 12 85 11 [3,1,0,9,0,7,10,5,0,2,6] [] [] t111102 = true := by
  dsimp only [t111102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150586_ok,t150587_ok,t150588_ok,t150589_ok]
  decide +kernel
def t111101 : CertTree := (.branch false t150582 [(2,t150583),(6,t150584),(8,t150585)])
theorem t111101_ok : checkTreeNode 12 85 11 [3,1,0,9,10,7,0,5,0,2,6] [] [] t111101 = true := by
  dsimp only [t111101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150582_ok,t150583_ok,t150584_ok,t150585_ok]
  decide +kernel
def t111100 : CertTree := (.dual 10003 [(1429,p 0x172d282641cc3c62902946),(1428,p 0x739c294a)] [])
theorem t111100_ok : checkTreeNode 12 85 11 [3,1,10,9,0,7,0,5,0,2,6] [] [] t111100 = true := by
  decide +kernel
def t111099 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t111099_ok : checkTreeNode 12 85 11 [3,1,0,9,0,7,0,5,0,2,6] [10] [] t111099 = true := by
  decide +kernel
def t76469 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76469_ok : checkTreeNode 12 85 10 [2,0,1,0,5,0,8,6,9,4,3] [] [] t76469 = true := by
  decide +kernel
def t76468 : CertTree := (.conflictDup 4 6 6 8)
theorem t76468_ok : checkTreeNode 12 85 10 [2,0,1,0,5,9,8,6,0,4,3] [] [] t76468 = true := by
  decide +kernel
def t76467 : CertTree := (.conflictDup 3 5 6 8)
theorem t76467_ok : checkTreeNode 12 85 10 [2,0,1,9,5,0,8,6,0,4,3] [] [] t76467 = true := by
  decide +kernel
def t76466 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e44831468c41852082902),(1,p 0x94a4318c),(1,p 0x318c)] [])
theorem t76466_ok : checkTreeNode 12 85 10 [2,9,1,0,5,0,8,6,0,4,3] [] [] t76466 = true := by
  decide +kernel
def t76465 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76465_ok : checkTreeNode 12 85 10 [2,0,1,0,5,0,8,6,0,4,3] [9] [] t76465 = true := by
  decide +kernel
def t76464 : CertTree := (.conflictDup 4 6 8 10)
theorem t76464_ok : checkTreeNode 12 85 10 [2,0,1,0,5,8,0,6,9,4,3] [] [] t76464 = true := by
  decide +kernel
def t76463 : CertTree := (.branch false t115699 [(1,t115700),(3,t115701),(8,t115702)])
theorem t76463_ok : checkTreeNode 12 85 10 [2,0,1,0,5,8,9,6,0,4,3] [] [] t76463 = true := by
  dsimp only [t76463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115699_ok,t115700_ok,t115701_ok,t115702_ok]
  decide +kernel
def t76462 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76462_ok : checkTreeNode 12 85 10 [2,0,1,9,5,8,0,6,0,4,3] [] [] t76462 = true := by
  decide +kernel
def t76461 : CertTree := (.dual 10 [(1,p 0x5cb4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t76461_ok : checkTreeNode 12 85 10 [2,9,1,0,5,8,0,6,0,4,3] [] [] t76461 = true := by
  decide +kernel
def t76460 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76460_ok : checkTreeNode 12 85 10 [2,0,1,0,5,8,0,6,0,4,3] [9] [] t76460 = true := by
  decide +kernel
def t76459 : CertTree := (.dual 10003 [(357,p 0x990628d1483122082),(1072,p 0x88e628d1483122082),(357,p 0xd18c50a1082),(357,p 0xa1082)] [])
theorem t76459_ok : checkTreeNode 12 85 10 [2,0,1,0,5,0,6,8,9,4,3] [] [] t76459 = true := by
  decide +kernel
def t76458 : CertTree := (.conflictDup 4 6 6 8)
theorem t76458_ok : checkTreeNode 12 85 10 [2,0,1,0,5,9,6,8,0,4,3] [] [] t76458 = true := by
  decide +kernel
def t76457 : CertTree := (.conflictDup 3 5 6 8)
theorem t76457_ok : checkTreeNode 12 85 10 [2,0,1,9,5,0,6,8,0,4,3] [] [] t76457 = true := by
  decide +kernel
def t76456 : CertTree := (.advance 1 3 t115698)
theorem t76456_ok : checkTreeNode 12 85 10 [2,9,1,0,5,0,6,8,0,4,3] [] [] t76456 = true := by
  dsimp only [t76456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115698_ok]
  decide +kernel
def t76455 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76455_ok : checkTreeNode 12 85 10 [2,0,1,0,5,0,6,8,0,4,3] [9] [] t76455 = true := by
  decide +kernel
def t76454 : CertTree := (.conflictDup 4 6 8 10)
theorem t76454_ok : checkTreeNode 12 85 10 [2,0,1,0,5,8,6,0,9,4,3] [] [] t76454 = true := by
  decide +kernel
def t76453 : CertTree := (.branch false t115694 [(1,t115695),(3,t115696),(8,t115697)])
theorem t76453_ok : checkTreeNode 12 85 10 [2,0,1,0,5,8,6,9,0,4,3] [] [] t76453 = true := by
  dsimp only [t76453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115694_ok,t115695_ok,t115696_ok,t115697_ok]
  decide +kernel
def t76452 : CertTree := (.conflictDup 3 5 5 7)
theorem t76452_ok : checkTreeNode 12 85 10 [2,0,1,9,5,8,6,0,0,4,3] [] [] t76452 = true := by
  decide +kernel
def t76451 : CertTree := (.dual 2 [(2,p 0x4c84202108)] [])
theorem t76451_ok : checkTreeNode 12 85 10 [2,9,1,0,5,8,6,0,0,4,3] [] [] t76451 = true := by
  decide +kernel
def t76450 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t76450_ok : checkTreeNode 12 85 10 [2,0,1,0,5,8,6,0,0,4,3] [9] [] t76450 = true := by
  decide +kernel
def t76449 : CertTree := (.dual 8 [(1,p 0x1120e60e728b14830e1882),(1,p 0x88e730b14830e1882)] [])
theorem t76449_ok : checkTreeNode 12 85 10 [2,0,1,0,5,6,0,8,9,4,3] [] [] t76449 = true := by
  decide +kernel
def t76448 : CertTree := (.branch false t115690 [(1,t115691),(3,t115692),(8,t115693)])
theorem t76448_ok : checkTreeNode 12 85 10 [2,0,1,0,5,6,9,8,0,4,3] [] [] t76448 = true := by
  dsimp only [t76448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115690_ok,t115691_ok,t115692_ok,t115693_ok]
  decide +kernel
def t76447 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76447_ok : checkTreeNode 12 85 10 [2,0,1,9,5,6,0,8,0,4,3] [] [] t76447 = true := by
  decide +kernel
def t76446 : CertTree := (.conflictDup 0 2 4 6)
theorem t76446_ok : checkTreeNode 12 85 10 [2,9,1,0,5,6,0,8,0,4,3] [] [] t76446 = true := by
  decide +kernel
def t76445 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76445_ok : checkTreeNode 12 85 10 [2,0,1,0,5,6,0,8,0,4,3] [9] [] t76445 = true := by
  decide +kernel
def t76444 : CertTree := (.dual 16 [(1,p 0x17250710830b14830e1882),(3,p 0x990838b14830e1882)] [])
theorem t76444_ok : checkTreeNode 12 85 10 [2,0,1,0,5,6,8,0,9,4,3] [] [] t76444 = true := by
  decide +kernel
def t76443 : CertTree := (.branch false t115686 [(1,t115687),(3,t115688),(8,t115689)])
theorem t76443_ok : checkTreeNode 12 85 10 [2,0,1,0,5,6,8,9,0,4,3] [] [] t76443 = true := by
  dsimp only [t76443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115686_ok,t115687_ok,t115688_ok,t115689_ok]
  decide +kernel
def t76442 : CertTree := (.conflictDup 3 5 5 7)
theorem t76442_ok : checkTreeNode 12 85 10 [2,0,1,9,5,6,8,0,0,4,3] [] [] t76442 = true := by
  decide +kernel
def t76441 : CertTree := (.conflictDup 0 2 4 6)
theorem t76441_ok : checkTreeNode 12 85 10 [2,9,1,0,5,6,8,0,0,4,3] [] [] t76441 = true := by
  decide +kernel
def t76440 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t76440_ok : checkTreeNode 12 85 10 [2,0,1,0,5,6,8,0,0,4,3] [9] [] t76440 = true := by
  decide +kernel
def t72980 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t72980_ok : checkTreeNode 12 85 10 [3,1,0,0,0,7,0,5,9,2,6] [] [] t72980 = true := by
  decide +kernel
def t72979 : CertTree := (.branch false t111109 [(2,t111110),(3,t111111),(4,t111112),(8,t111113)])
theorem t72979_ok : checkTreeNode 12 85 10 [3,1,0,0,0,7,9,5,0,2,6] [] [] t72979 = true := by
  dsimp only [t72979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111109_ok,t111110_ok,t111111_ok,t111112_ok,t111113_ok]
  decide +kernel
def t72978 : CertTree := (.branch false t111104 [(2,t111105),(3,t111106),(6,t111107),(8,t111108)])
theorem t72978_ok : checkTreeNode 12 85 10 [3,1,0,0,9,7,0,5,0,2,6] [] [] t72978 = true := by
  dsimp only [t72978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111104_ok,t111105_ok,t111106_ok,t111107_ok,t111108_ok]
  decide +kernel
def t72977 : CertTree := (.branch false t111099 [(2,t111100),(4,t111101),(6,t111102),(8,t111103)])
theorem t72977_ok : checkTreeNode 12 85 10 [3,1,0,9,0,7,0,5,0,2,6] [] [] t72977 = true := by
  dsimp only [t72977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111099_ok,t111100_ok,t111101_ok,t111102_ok,t111103_ok]
  decide +kernel
def t72976 : CertTree := (.dual 10002 [(1429,p 0xb96941120e61e68841842082102),(714,p 0x1494911ce61a2108),(714,p 0x1ce7162108)] [])
theorem t72976_ok : checkTreeNode 12 85 10 [3,1,9,0,0,7,0,5,0,2,6] [] [] t72976 = true := by
  decide +kernel
def t72975 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t72975_ok : checkTreeNode 12 85 10 [3,1,0,0,0,7,0,5,0,2,6] [9] [] t72975 = true := by
  decide +kernel
def t41238 : CertTree := (.dual 10001 [(263,p 0x2e990628f1883162882),(790,p 0x2688e628d1483122082),(789,p 0x89e318a14840e1882)] [])
theorem t41238_ok : checkTreeNode 12 85 9 [2,0,1,0,5,0,0,6,8,4,3] [] [] t41238 = true := by
  decide +kernel
def t41237 : CertTree := (.branch false t76465 [(1,t76466),(3,t76467),(5,t76468),(8,t76469)])
theorem t41237_ok : checkTreeNode 12 85 9 [2,0,1,0,5,0,8,6,0,4,3] [] [] t41237 = true := by
  dsimp only [t41237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76465_ok,t76466_ok,t76467_ok,t76468_ok,t76469_ok]
  decide +kernel
def t41236 : CertTree := (.branch false t76460 [(1,t76461),(3,t76462),(6,t76463),(8,t76464)])
theorem t41236_ok : checkTreeNode 12 85 9 [2,0,1,0,5,8,0,6,0,4,3] [] [] t41236 = true := by
  dsimp only [t41236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76460_ok,t76461_ok,t76462_ok,t76463_ok,t76464_ok]
  decide +kernel
def t41235 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t41235_ok : checkTreeNode 12 85 9 [2,0,1,8,5,0,0,6,0,4,3] [] [] t41235 = true := by
  decide +kernel
def t41234 : CertTree := (.dual 20 [(1,p 0xb96941544831468c41852082902),(2,p 0x5cb4a089e318a2c520c2104),(6,p 0x1e318c)] [])
theorem t41234_ok : checkTreeNode 12 85 9 [2,8,1,0,5,0,0,6,0,4,3] [] [] t41234 = true := by
  decide +kernel
def t41233 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t41233_ok : checkTreeNode 12 85 9 [2,0,1,0,5,0,0,6,0,4,3] [8] [] t41233 = true := by
  decide +kernel
def t41232 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t41232_ok : checkTreeNode 12 85 9 [2,0,1,0,5,0,6,0,8,4,3] [] [] t41232 = true := by
  decide +kernel
def t41231 : CertTree := (.branch false t76455 [(1,t76456),(3,t76457),(5,t76458),(8,t76459)])
theorem t41231_ok : checkTreeNode 12 85 9 [2,0,1,0,5,0,6,8,0,4,3] [] [] t41231 = true := by
  dsimp only [t41231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76455_ok,t76456_ok,t76457_ok,t76458_ok,t76459_ok]
  decide +kernel
def t41230 : CertTree := (.branch false t76450 [(1,t76451),(3,t76452),(7,t76453),(8,t76454)])
theorem t41230_ok : checkTreeNode 12 85 9 [2,0,1,0,5,8,6,0,0,4,3] [] [] t41230 = true := by
  dsimp only [t41230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76450_ok,t76451_ok,t76452_ok,t76453_ok,t76454_ok]
  decide +kernel
def t41229 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t41229_ok : checkTreeNode 12 85 9 [2,0,1,8,5,0,6,0,0,4,3] [] [] t41229 = true := by
  decide +kernel
def t41228 : CertTree := (.dual 10002 [(1667,p 0xba6420e3c731458a41842082102),(3333,p 0x4c8420318c),(1667,p 0x4210)] [])
theorem t41228_ok : checkTreeNode 12 85 9 [2,8,1,0,5,0,6,0,0,4,3] [] [] t41228 = true := by
  decide +kernel
def t41227 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t41227_ok : checkTreeNode 12 85 9 [2,0,1,0,5,0,6,0,0,4,3] [8] [] t41227 = true := by
  decide +kernel
def t41226 : CertTree := (.dual 4 [(1,p 0x5511ce60e728b14830e1882)] [])
theorem t41226_ok : checkTreeNode 12 85 9 [2,0,1,0,5,6,0,0,8,4,3] [] [] t41226 = true := by
  decide +kernel
def t41225 : CertTree := (.branch false t76445 [(1,t76446),(3,t76447),(6,t76448),(8,t76449)])
theorem t41225_ok : checkTreeNode 12 85 9 [2,0,1,0,5,6,0,8,0,4,3] [] [] t41225 = true := by
  dsimp only [t41225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76445_ok,t76446_ok,t76447_ok,t76448_ok,t76449_ok]
  decide +kernel
def t41224 : CertTree := (.branch false t76440 [(1,t76441),(3,t76442),(7,t76443),(8,t76444)])
theorem t41224_ok : checkTreeNode 12 85 9 [2,0,1,0,5,6,8,0,0,4,3] [] [] t41224 = true := by
  dsimp only [t41224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76440_ok,t76441_ok,t76442_ok,t76443_ok,t76444_ok]
  decide +kernel
def t41223 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t41223_ok : checkTreeNode 12 85 9 [2,0,1,8,5,6,0,0,0,4,3] [] [] t41223 = true := by
  decide +kernel
def t41222 : CertTree := (.conflictDup 0 3 4 6)
theorem t41222_ok : checkTreeNode 12 85 9 [2,8,1,0,5,6,0,0,0,4,3] [] [] t41222 = true := by
  decide +kernel
def t41221 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t41221_ok : checkTreeNode 12 85 9 [2,0,1,0,5,6,0,0,0,4,3] [8] [] t41221 = true := by
  decide +kernel
def t39438 : CertTree := (.branch false t72975 [(2,t72976),(3,t72977),(4,t72978),(6,t72979),(8,t72980)])
theorem t39438_ok : checkTreeNode 12 85 9 [3,1,0,0,0,7,0,5,0,2,6] [] [] t39438 = true := by
  dsimp only [t39438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72975_ok,t72976_ok,t72977_ok,t72978_ok,t72979_ok,t72980_ok]
  decide +kernel
def t20360 : CertTree := (.branch false t41233 [(1,t41234),(3,t41235),(5,t41236),(6,t41237),(8,t41238)])
theorem t20360_ok : checkTreeNode 12 85 8 [2,0,1,0,5,0,0,6,0,4,3] [] [] t20360 = true := by
  dsimp only [t20360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41233_ok,t41234_ok,t41235_ok,t41236_ok,t41237_ok,t41238_ok]
  decide +kernel
def t20359 : CertTree := (.branch false t41227 [(1,t41228),(3,t41229),(5,t41230),(7,t41231),(8,t41232)])
theorem t20359_ok : checkTreeNode 12 85 8 [2,0,1,0,5,0,6,0,0,4,3] [] [] t20359 = true := by
  dsimp only [t20359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41227_ok,t41228_ok,t41229_ok,t41230_ok,t41231_ok,t41232_ok]
  decide +kernel
def t20358 : CertTree := (.branch false t41221 [(1,t41222),(3,t41223),(6,t41224),(7,t41225),(8,t41226)])
theorem t20358_ok : checkTreeNode 12 85 8 [2,0,1,0,5,6,0,0,0,4,3] [] [] t20358 = true := by
  dsimp only [t20358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41221_ok,t41222_ok,t41223_ok,t41224_ok,t41225_ok,t41226_ok]
  decide +kernel
def t19600 : CertTree := (.dual 48 [(2,p 0x5d344f34518828c2),(1,p 0x4d13cd2c418820c2),(2,p 0x4513cd24418820c2),(3,p 0x44f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t19600_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,0,5,7,2,6] [] [] t19600 = true := by
  decide +kernel
def t19599 : CertTree := (.dual 8 [(1,p 0x172d2814939144d2c518820c2),(1,p 0x318c)] [])
theorem t19599_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,7,5,0,2,6] [] [] t19599 = true := by
  decide +kernel
def t19598 : CertTree := (.advance 9 11 t39438)
theorem t19598_ok : checkTreeNode 12 85 8 [3,1,0,0,0,7,0,5,0,2,6] [] [] t19598 = true := by
  dsimp only [t19598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39438_ok]
  decide +kernel
def t19597 : CertTree := (.dual 8 [(1,p 0x172d282a890628d2c518820c2),(1,p 0x318c)] [])
theorem t19597_ok : checkTreeNode 12 85 8 [3,1,0,0,7,0,0,5,0,2,6] [] [] t19597 = true := by
  decide +kernel
def t19596 : CertTree := (.dual 10002 [(714,p 0x172d282a8a231482c518820c2),(715,p 0x172d282289e314824418820c2),(714,p 0x79a294a)] [])
theorem t19596_ok : checkTreeNode 12 85 8 [3,1,0,7,0,0,0,5,0,2,6] [] [] t19596 = true := by
  decide +kernel
def t19595 : CertTree := (.conflictDup 1 3 9 11)
theorem t19595_ok : checkTreeNode 12 85 8 [3,1,7,0,0,0,0,5,0,2,6] [] [] t19595 = true := by
  decide +kernel
def t19594 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t19594_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,0,5,0,2,6] [7] [] t19594 = true := by
  decide +kernel
def t9357 : CertTree := (.dual 10001 [(1667,p 0xba278e628b14830e1882),(833,p 0x99e78c628b14830e1882),(833,p 0x1e318c),(834,p 0x39ce)] [])
theorem t9357_ok : checkTreeNode 12 85 7 [2,0,1,0,5,0,0,0,6,4,3] [] [] t9357 = true := by
  decide +kernel
def t9356 : CertTree := (.advance 9 11 t20360)
theorem t9356_ok : checkTreeNode 12 85 7 [2,0,1,0,5,0,0,6,0,4,3] [] [] t9356 = true := by
  dsimp only [t9356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20360_ok]
  decide +kernel
def t9355 : CertTree := (.advance 9 11 t20359)
theorem t9355_ok : checkTreeNode 12 85 7 [2,0,1,0,5,0,6,0,0,4,3] [] [] t9355 = true := by
  dsimp only [t9355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20359_ok]
  decide +kernel
def t9354 : CertTree := (.advance 9 11 t20358)
theorem t9354_ok : checkTreeNode 12 85 7 [2,0,1,0,5,6,0,0,0,4,3] [] [] t9354 = true := by
  dsimp only [t9354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20358_ok]
  decide +kernel
def t9353 : CertTree := (.conflictDup 2 4 9 11)
theorem t9353_ok : checkTreeNode 12 85 7 [2,0,1,6,5,0,0,0,0,4,3] [] [] t9353 = true := by
  decide +kernel
def t9352 : CertTree := (.conflictDup 1 3 9 11)
theorem t9352_ok : checkTreeNode 12 85 7 [2,6,1,0,5,0,0,0,0,4,3] [] [] t9352 = true := by
  decide +kernel
def t9351 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t9351_ok : checkTreeNode 12 85 7 [2,0,1,0,5,0,0,0,0,4,3] [6] [] t9351 = true := by
  decide +kernel
def t9016 : CertTree := (.branch false t19594 [(2,t19595),(3,t19596),(4,t19597),(5,t19598),(6,t19599),(8,t19600)])
theorem t9016_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,0,5,0,2,6] [] [] t9016 = true := by
  dsimp only [t9016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19594_ok,t19595_ok,t19596_ok,t19597_ok,t19598_ok,t19599_ok,t19600_ok]
  decide +kernel
def t9015 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05d344f34518828c2),(1,p 0xb96b50b5a45ad04d13cd2c418820c2),(2,p 0xb96b50b5a45ad04513cd24418820c2),(3,p 0x5cb5a85ad244f34b1c318818c2),(1,p 0x172d6a1e6962108),(15,p 0x5ad6)] [])
theorem t9015_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,0,5,6,2,0] [] [] t9015 = true := by
  decide +kernel
def t9014 : CertTree := (.dual 10003 [(455,p 0xb96b5172d2814939144d2c518820c2),(454,p 0xb96b5172d2812939144d2c518820c2),(455,p 0xb96b5172d2812939144d24418820c2),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t9014_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,6,5,0,2,0] [] [] t9014 = true := by
  decide +kernel
def t9013 : CertTree := (.dual 10003 [(455,p 0xb96b5172d282a41cc44d2c518820c2),(454,p 0xb96b5172d282641cc44d2c518820c2),(455,p 0xb96b5172d282641cc44d24418820c2),(454,p 0x2e5ad4),(3637,p 0x5ad6)] [])
theorem t9013_ok : checkTreeNode 12 85 7 [3,1,0,0,0,6,0,5,0,2,0] [] [] t9013 = true := by
  decide +kernel
def t9012 : CertTree := (.dual 16 [(1,p 0xb96b5172d282a890628d2c518828c2),(1,p 0xb96b5172d282a890628d2c418820c2),(2,p 0xb5ac318c)] [])
theorem t9012_ok : checkTreeNode 12 85 7 [3,1,0,0,6,0,0,5,0,2,0] [] [] t9012 = true := by
  decide +kernel
def t9011 : CertTree := (.dual 50 [(1,p 0xb96b5172d282eaa2414834618830c2),(1,p 0xb96b5172d282eaa2414834518828c2),(4,p 0xb96b5172d282689e31482c418820c2)] [])
theorem t9011_ok : checkTreeNode 12 85 7 [3,1,0,6,0,0,0,5,0,2,0] [] [] t9011 = true := by
  decide +kernel
def t9010 : CertTree := (.dual 48 [(2,p 0xb96b5172d282e9a278c41852082902),(1,p 0xb96b5172d282689e68a41842082102),(2,p 0xb96b5172d282289e68841842082102),(3,p 0x2e5ad42d292279a2908),(1,p 0x172d6a1e6962108),(15,p 0x5ad6)] [])
theorem t9010_ok : checkTreeNode 12 85 7 [3,1,6,0,0,0,0,5,0,2,0] [] [] t9010 = true := by
  decide +kernel
def t9009 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505d344f34518828c2),(1,p 0x172d6a2e5a504d13cd2c418820c2),(2,p 0x172d6a2e5a504513cd24418820c2),(3,p 0x5cb5a85a5244f34b1c318818c2),(1,p 0x172d6a1e6962108),(15,p 0x5ad6)] [])
theorem t9009_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,0,5,0,2,0] [6] [] t9009 = true := by
  decide +kernel
def t3697 : CertTree := (.branch false t9351 [(1,t9352),(3,t9353),(5,t9354),(6,t9355),(7,t9356),(8,t9357)])
theorem t3697_ok : checkTreeNode 12 85 6 [2,0,1,0,5,0,0,0,0,4,3] [] [] t3697 = true := by
  dsimp only [t3697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9351_ok,t9352_ok,t9353_ok,t9354_ok,t9355_ok,t9356_ok,t9357_ok]
  decide +kernel
def t3696 : CertTree := (.dual 9999 [(312,p 0x2ebaa89e394818a3162882),(626,p 0x2eba689e314814a3122082),(624,p 0x2eaa289a314814a3122082),(625,p 0x1e318c),(626,p 0x39ce)] [])
theorem t3696_ok : checkTreeNode 12 85 6 [2,0,1,5,0,0,0,0,0,4,3] [] [] t3696 = true := by
  decide +kernel
def t3695 : CertTree := (.conflictDup 0 2 9 11)
theorem t3695_ok : checkTreeNode 12 85 6 [2,5,1,0,0,0,0,0,0,4,3] [] [] t3695 = true := by
  decide +kernel
def t3694 : CertTree := (.dual 48 [(2,p 0x5d75d344f1883162882),(1,p 0x5d74d13cd1483122082),(2,p 0x5d74513cd1083122082),(3,p 0x174513cd14840e1882),(1,p 0x44f34b10840a1082)] [])
theorem t3694_ok : checkTreeNode 12 85 6 [2,0,1,0,0,0,0,0,0,4,3] [5] [] t3694 = true := by
  decide +kernel
def t3419 : CertTree := (.dual 10000 [(645,p 0xbaeaa699e68a41852082902),(323,p 0xbaa9a679a48841842082102),(2903,p 0xba689e6962108),(1290,p 0x9a279a294a)] [])
theorem t3419_ok : checkTreeNode 12 85 6 [3,1,5,0,0,0,0,0,0,0,2] [] [] t3419 = true := by
  decide +kernel
def t3418 : CertTree := (.dual 48 [(2,p 0x175d75d344f34518828c2),(1,p 0x175d74d13cd2c418820c2),(2,p 0x175d74513cd24418820c2),(3,p 0x175d144f34b1c318818c2),(1,p 0xb52889e6962108)] [])
theorem t3418_ok : checkTreeNode 12 85 6 [3,1,0,0,0,0,0,0,0,0,2] [5] [] t3418 = true := by
  decide +kernel
def t3397 : CertTree := (.dual 10000 [(98,p 0x172d6a16b4975d33cf2c518828c2),(98,p 0x172d6a16b4975513cd24418820c2),(882,p 0x172d6a16b4974cf3cd24418820c2),(393,p 0x172d6a16b49544f34b1c318818c2),(686,p 0x172d6a16b4933cf34b1c318818c2),(980,p 0x172d6a1e6962108),(392,p 0xb5ac39ce)] [])
theorem t3397_ok : checkTreeNode 12 85 6 [3,1,0,0,0,0,0,0,5,2,0] [] [] t3397 = true := by
  decide +kernel
def t3396 : CertTree := (.branch false t9009 [(2,t9010),(3,t9011),(4,t9012),(5,t9013),(6,t9014),(8,t9015),(10,t9016)])
theorem t3396_ok : checkTreeNode 12 85 6 [3,1,0,0,0,0,0,5,0,2,0] [] [] t3396 = true := by
  dsimp only [t3396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9009_ok,t9010_ok,t9011_ok,t9012_ok,t9013_ok,t9014_ok,t9015_ok,t9016_ok]
  decide +kernel
end Pure12L85
