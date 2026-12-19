import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202886 : CertTree := (.conflictDup 5 7 8 11)
theorem t202886_ok : checkTreeNode 12 85 15 [1,4,0,9,6,7,14,2,10,8,3] [] [] t202886 = true := by
  decide +kernel
def t202885 : CertTree := (.conflictDup 1 3 8 10)
theorem t202885_ok : checkTreeNode 12 85 15 [1,4,14,9,6,7,0,2,10,8,3] [] [] t202885 = true := by
  decide +kernel
def t202884 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t202884_ok : checkTreeNode 12 85 15 [1,4,0,9,6,7,0,2,10,8,3] [14] [] t202884 = true := by
  decide +kernel
def t202883 : CertTree := (.conflictDup 5 7 7 11)
theorem t202883_ok : checkTreeNode 12 85 15 [1,4,0,7,6,9,14,2,10,8,3] [] [] t202883 = true := by
  decide +kernel
def t202882 : CertTree := (.conflictDup 2 4 8 11)
theorem t202882_ok : checkTreeNode 12 85 15 [1,4,14,7,6,9,0,2,10,8,3] [] [] t202882 = true := by
  decide +kernel
def t202881 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t202881_ok : checkTreeNode 12 85 15 [1,4,0,7,6,9,0,2,10,8,3] [14] [] t202881 = true := by
  decide +kernel
def t189682 : CertTree := (.conflictDup 4 7 8 11)
theorem t189682_ok : checkTreeNode 12 85 14 [1,4,0,12,6,8,9,2,13,7,3] [] [] t189682 = true := by
  decide +kernel
def t189681 : CertTree := (.conflictDup 1 3 5 7)
theorem t189681_ok : checkTreeNode 12 85 14 [1,4,13,12,6,8,9,2,0,7,3] [] [] t189681 = true := by
  decide +kernel
def t189680 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189680_ok : checkTreeNode 12 85 14 [1,4,0,12,6,8,9,2,0,7,3] [13] [] t189680 = true := by
  decide +kernel
def t189679 : CertTree := (.conflictDup 5 8 8 10)
theorem t189679_ok : checkTreeNode 12 85 14 [1,4,10,0,6,12,7,2,13,8,3] [] [] t189679 = true := by
  decide +kernel
def t189678 : CertTree := (.conflictDup 3 5 5 7)
theorem t189678_ok : checkTreeNode 12 85 14 [1,4,10,13,6,12,7,2,0,8,3] [] [] t189678 = true := by
  decide +kernel
def t189677 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189677_ok : checkTreeNode 12 85 14 [1,4,10,0,6,12,7,2,0,8,3] [13] [] t189677 = true := by
  decide +kernel
def t189676 : CertTree := (.conflictDup 1 4 7 11)
theorem t189676_ok : checkTreeNode 12 85 14 [1,4,10,12,6,0,7,2,13,8,3] [] [] t189676 = true := by
  decide +kernel
def t189675 : CertTree := (.conflictDup 2 4 5 8)
theorem t189675_ok : checkTreeNode 12 85 14 [1,4,10,12,6,13,7,2,0,8,3] [] [] t189675 = true := by
  decide +kernel
def t189674 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189674_ok : checkTreeNode 12 85 14 [1,4,10,12,6,0,7,2,0,8,3] [13] [] t189674 = true := by
  decide +kernel
def t189673 : CertTree := (.branch false t202884 [(2,t202885),(6,t202886)])
theorem t189673_ok : checkTreeNode 12 85 14 [1,4,0,9,6,7,0,2,10,8,3] [] [] t189673 = true := by
  dsimp only [t189673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202884_ok,t202885_ok,t202886_ok]
  decide +kernel
def t189672 : CertTree := (.branch false t202881 [(2,t202882),(6,t202883)])
theorem t189672_ok : checkTreeNode 12 85 14 [1,4,0,7,6,9,0,2,10,8,3] [] [] t189672 = true := by
  dsimp only [t189672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202881_ok,t202882_ok,t202883_ok]
  decide +kernel
def t163465 : CertTree := (.conflictDup 5 8 8 10)
theorem t163465_ok : checkTreeNode 12 85 13 [1,4,0,0,6,8,9,2,12,7,3] [] [] t163465 = true := by
  decide +kernel
def t163464 : CertTree := (.branch false t189680 [(2,t189681),(8,t189682)])
theorem t163464_ok : checkTreeNode 12 85 13 [1,4,0,12,6,8,9,2,0,7,3] [] [] t163464 = true := by
  dsimp only [t163464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189680_ok,t189681_ok,t189682_ok]
  decide +kernel
def t163463 : CertTree := (.conflictDup 0 3 5 7)
theorem t163463_ok : checkTreeNode 12 85 13 [1,4,12,0,6,8,9,2,0,7,3] [] [] t163463 = true := by
  decide +kernel
def t163462 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t163462_ok : checkTreeNode 12 85 13 [1,4,0,0,6,8,9,2,0,7,3] [12] [] t163462 = true := by
  decide +kernel
def t163461 : CertTree := (.conflictDup 5 7 8 10)
theorem t163461_ok : checkTreeNode 12 85 13 [1,4,0,9,6,8,11,2,12,7,3] [] [] t163461 = true := by
  decide +kernel
def t163460 : CertTree := (.conflictDup 2 4 5 8)
theorem t163460_ok : checkTreeNode 12 85 13 [1,4,12,9,6,8,11,2,0,7,3] [] [] t163460 = true := by
  decide +kernel
def t163459 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t163459_ok : checkTreeNode 12 85 13 [1,4,0,9,6,8,11,2,0,7,3] [12] [] t163459 = true := by
  decide +kernel
def t163458 : CertTree := (.conflictDup 3 5 6 8)
theorem t163458_ok : checkTreeNode 12 85 13 [1,4,0,8,6,0,12,2,9,7,3] [] [] t163458 = true := by
  decide +kernel
def t163457 : CertTree := (.conflictDup 4 6 7 10)
theorem t163457_ok : checkTreeNode 12 85 13 [1,4,0,8,6,12,0,2,9,7,3] [] [] t163457 = true := by
  decide +kernel
def t163456 : CertTree := (.conflictDup 1 3 8 10)
theorem t163456_ok : checkTreeNode 12 85 13 [1,4,12,8,6,0,0,2,9,7,3] [] [] t163456 = true := by
  decide +kernel
def t163455 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t163455_ok : checkTreeNode 12 85 13 [1,4,0,8,6,0,0,2,9,7,3] [12] [] t163455 = true := by
  decide +kernel
def t163454 : CertTree := (.conflictDup 5 8 8 11)
theorem t163454_ok : checkTreeNode 12 85 13 [1,4,0,8,6,9,11,2,12,7,3] [] [] t163454 = true := by
  decide +kernel
def t163453 : CertTree := (.conflictDup 2 4 5 7)
theorem t163453_ok : checkTreeNode 12 85 13 [1,4,12,8,6,9,11,2,0,7,3] [] [] t163453 = true := by
  decide +kernel
def t163452 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t163452_ok : checkTreeNode 12 85 13 [1,4,0,8,6,9,11,2,0,7,3] [12] [] t163452 = true := by
  decide +kernel
def t163451 : CertTree := (.conflictDup 4 7 8 11)
theorem t163451_ok : checkTreeNode 12 85 13 [1,4,0,0,6,10,7,2,12,8,3] [] [] t163451 = true := by
  decide +kernel
def t163450 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t163450_ok : checkTreeNode 12 85 13 [1,4,0,12,6,10,7,2,0,8,3] [] [] t163450 = true := by
  decide +kernel
def t163449 : CertTree := (.conflictDup 0 3 5 7)
theorem t163449_ok : checkTreeNode 12 85 13 [1,4,12,0,6,10,7,2,0,8,3] [] [] t163449 = true := by
  decide +kernel
def t163448 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t163448_ok : checkTreeNode 12 85 13 [1,4,0,0,6,10,7,2,0,8,3] [12] [] t163448 = true := by
  decide +kernel
def t163447 : CertTree := (.conflictDup 1 3 7 9)
theorem t163447_ok : checkTreeNode 12 85 13 [1,4,10,0,6,0,7,2,12,8,3] [] [] t163447 = true := by
  decide +kernel
def t163446 : CertTree := (.branch false t189677 [(3,t189678),(8,t189679)])
theorem t163446_ok : checkTreeNode 12 85 13 [1,4,10,0,6,12,7,2,0,8,3] [] [] t163446 = true := by
  dsimp only [t163446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189677_ok,t189678_ok,t189679_ok]
  decide +kernel
def t163445 : CertTree := (.branch false t189674 [(5,t189675),(8,t189676)])
theorem t163445_ok : checkTreeNode 12 85 13 [1,4,10,12,6,0,7,2,0,8,3] [] [] t163445 = true := by
  dsimp only [t163445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189674_ok,t189675_ok,t189676_ok]
  decide +kernel
def t163444 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t163444_ok : checkTreeNode 12 85 13 [1,4,10,0,6,0,7,2,0,8,3] [12] [] t163444 = true := by
  decide +kernel
def t163443 : CertTree := (.advance 4 6 t189673)
theorem t163443_ok : checkTreeNode 12 85 13 [1,4,0,9,6,7,0,2,10,8,3] [] [] t163443 = true := by
  dsimp only [t163443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189673_ok]
  decide +kernel
def t163442 : CertTree := (.advance 3 5 t189672)
theorem t163442_ok : checkTreeNode 12 85 13 [1,4,0,7,6,9,0,2,10,8,3] [] [] t163442 = true := by
  dsimp only [t163442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189672_ok]
  decide +kernel
def t125761 : CertTree := (.branch false t163462 [(2,t163463),(3,t163464),(8,t163465)])
theorem t125761_ok : checkTreeNode 12 85 12 [1,4,0,0,6,8,9,2,0,7,3] [] [] t125761 = true := by
  dsimp only [t125761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163462_ok,t163463_ok,t163464_ok,t163465_ok]
  decide +kernel
def t125760 : CertTree := (.conflictDup 3 6 7 11)
theorem t125760_ok : checkTreeNode 12 85 12 [1,4,0,9,6,8,0,2,11,7,3] [] [] t125760 = true := by
  decide +kernel
def t125759 : CertTree := (.branch false t163459 [(2,t163460),(8,t163461)])
theorem t125759_ok : checkTreeNode 12 85 12 [1,4,0,9,6,8,11,2,0,7,3] [] [] t125759 = true := by
  dsimp only [t125759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163459_ok,t163460_ok,t163461_ok]
  decide +kernel
def t125758 : CertTree := (.conflictDup 1 3 3 5)
theorem t125758_ok : checkTreeNode 12 85 12 [1,4,11,9,6,8,0,2,0,7,3] [] [] t125758 = true := by
  decide +kernel
def t125757 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125757_ok : checkTreeNode 12 85 12 [1,4,0,9,6,8,0,2,0,7,3] [11] [] t125757 = true := by
  decide +kernel
def t125756 : CertTree := (.branch false t163455 [(2,t163456),(5,t163457),(6,t163458)])
theorem t125756_ok : checkTreeNode 12 85 12 [1,4,0,8,6,0,0,2,9,7,3] [] [] t125756 = true := by
  dsimp only [t125756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163455_ok,t163456_ok,t163457_ok,t163458_ok]
  decide +kernel
def t125755 : CertTree := (.conflictDup 3 6 7 11)
theorem t125755_ok : checkTreeNode 12 85 12 [1,4,0,8,6,9,0,2,11,7,3] [] [] t125755 = true := by
  decide +kernel
def t125754 : CertTree := (.branch false t163452 [(2,t163453),(8,t163454)])
theorem t125754_ok : checkTreeNode 12 85 12 [1,4,0,8,6,9,11,2,0,7,3] [] [] t125754 = true := by
  dsimp only [t125754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163452_ok,t163453_ok,t163454_ok]
  decide +kernel
def t125753 : CertTree := (.conflictDup 1 3 4 6)
theorem t125753_ok : checkTreeNode 12 85 12 [1,4,11,8,6,9,0,2,0,7,3] [] [] t125753 = true := by
  decide +kernel
def t125752 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125752_ok : checkTreeNode 12 85 12 [1,4,0,8,6,9,0,2,0,7,3] [11] [] t125752 = true := by
  decide +kernel
def t125751 : CertTree := (.conflictDup 0 3 7 9)
theorem t125751_ok : checkTreeNode 12 85 12 [1,4,8,0,6,9,0,2,11,7,3] [] [] t125751 = true := by
  decide +kernel
def t125750 : CertTree := (.conflictDup 0 3 6 8)
theorem t125750_ok : checkTreeNode 12 85 12 [1,4,8,0,6,9,11,2,0,7,3] [] [] t125750 = true := by
  decide +kernel
def t125749 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t125749_ok : checkTreeNode 12 85 12 [1,4,8,11,6,9,0,2,0,7,3] [] [] t125749 = true := by
  decide +kernel
def t125748 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t125748_ok : checkTreeNode 12 85 12 [1,4,8,0,6,9,0,2,0,7,3] [11] [] t125748 = true := by
  decide +kernel
def t125747 : CertTree := (.conflictDup 6 8 9 11)
theorem t125747_ok : checkTreeNode 12 85 12 [1,4,0,0,6,8,11,2,7,10,3] [] [] t125747 = true := by
  decide +kernel
def t125746 : CertTree := (.conflictDup 3 5 8 10)
theorem t125746_ok : checkTreeNode 12 85 12 [1,4,0,11,6,8,0,2,7,10,3] [] [] t125746 = true := by
  decide +kernel
def t125745 : CertTree := (.dual 2 [(1,p 0x839c2908)] [])
theorem t125745_ok : checkTreeNode 12 85 12 [1,4,11,0,6,8,0,2,7,10,3] [] [] t125745 = true := by
  decide +kernel
def t125744 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t125744_ok : checkTreeNode 12 85 12 [1,4,0,0,6,8,0,2,7,10,3] [11] [] t125744 = true := by
  decide +kernel
def t125743 : CertTree := (.conflictDup 4 6 9 11)
theorem t125743_ok : checkTreeNode 12 85 12 [1,4,0,10,6,8,0,2,7,11,3] [] [] t125743 = true := by
  decide +kernel
def t125742 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t125742_ok : checkTreeNode 12 85 12 [1,4,0,10,6,8,11,2,7,0,3] [] [] t125742 = true := by
  decide +kernel
def t125741 : CertTree := (.conflictDup 0 3 3 5)
theorem t125741_ok : checkTreeNode 12 85 12 [1,4,11,10,6,8,0,2,7,0,3] [] [] t125741 = true := by
  decide +kernel
def t125740 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t125740_ok : checkTreeNode 12 85 12 [1,4,0,10,6,8,0,2,7,0,3] [11] [] t125740 = true := by
  decide +kernel
def t125739 : CertTree := (.conflictDup 6 8 9 11)
theorem t125739_ok : checkTreeNode 12 85 12 [1,4,0,8,6,0,11,2,7,10,3] [] [] t125739 = true := by
  decide +kernel
def t125738 : CertTree := (.conflictDup 4 6 8 10)
theorem t125738_ok : checkTreeNode 12 85 12 [1,4,0,8,6,11,0,2,7,10,3] [] [] t125738 = true := by
  decide +kernel
def t125737 : CertTree := (.conflictDup 2 4 7 10)
theorem t125737_ok : checkTreeNode 12 85 12 [1,4,11,8,6,0,0,2,7,10,3] [] [] t125737 = true := by
  decide +kernel
def t125736 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t125736_ok : checkTreeNode 12 85 12 [1,4,0,8,6,0,0,2,7,10,3] [11] [] t125736 = true := by
  decide +kernel
def t125735 : CertTree := (.conflictDup 3 5 9 11)
theorem t125735_ok : checkTreeNode 12 85 12 [1,4,0,8,6,10,0,2,7,11,3] [] [] t125735 = true := by
  decide +kernel
def t125734 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t125734_ok : checkTreeNode 12 85 12 [1,4,0,8,6,10,11,2,7,0,3] [] [] t125734 = true := by
  decide +kernel
def t125733 : CertTree := (.conflictDup 0 3 4 6)
theorem t125733_ok : checkTreeNode 12 85 12 [1,4,11,8,6,10,0,2,7,0,3] [] [] t125733 = true := by
  decide +kernel
def t125732 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t125732_ok : checkTreeNode 12 85 12 [1,4,0,8,6,10,0,2,7,0,3] [11] [] t125732 = true := by
  decide +kernel
def t125731 : CertTree := (.branch false t163448 [(2,t163449),(3,t163450),(8,t163451)])
theorem t125731_ok : checkTreeNode 12 85 12 [1,4,0,0,6,10,7,2,0,8,3] [] [] t125731 = true := by
  dsimp only [t125731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163448_ok,t163449_ok,t163450_ok,t163451_ok]
  decide +kernel
def t125730 : CertTree := (.branch false t163444 [(3,t163445),(5,t163446),(8,t163447)])
theorem t125730_ok : checkTreeNode 12 85 12 [1,4,10,0,6,0,7,2,0,8,3] [] [] t125730 = true := by
  dsimp only [t125730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163444_ok,t163445_ok,t163446_ok,t163447_ok]
  decide +kernel
def t125729 : CertTree := (.advance 7 9 t163443)
theorem t125729_ok : checkTreeNode 12 85 12 [1,4,0,9,6,7,0,2,10,8,3] [] [] t125729 = true := by
  dsimp only [t125729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163443_ok]
  decide +kernel
def t125728 : CertTree := (.conflictDup 5 8 8 11)
theorem t125728_ok : checkTreeNode 12 85 12 [1,4,0,0,6,7,11,2,8,9,3] [] [] t125728 = true := by
  decide +kernel
def t125727 : CertTree := (.conflictDup 3 5 8 10)
theorem t125727_ok : checkTreeNode 12 85 12 [1,4,0,11,6,7,0,2,8,9,3] [] [] t125727 = true := by
  decide +kernel
def t125726 : CertTree := (.dual 2 [(1,p 0x839c2908)] [])
theorem t125726_ok : checkTreeNode 12 85 12 [1,4,11,0,6,7,0,2,8,9,3] [] [] t125726 = true := by
  decide +kernel
def t125725 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t125725_ok : checkTreeNode 12 85 12 [1,4,0,0,6,7,0,2,8,9,3] [11] [] t125725 = true := by
  decide +kernel
def t125724 : CertTree := (.conflictDup 3 6 8 11)
theorem t125724_ok : checkTreeNode 12 85 12 [1,4,0,9,6,7,0,2,8,11,3] [] [] t125724 = true := by
  decide +kernel
def t125723 : CertTree := (.conflictDup 4 6 6 8)
theorem t125723_ok : checkTreeNode 12 85 12 [1,4,0,9,6,7,11,2,8,0,3] [] [] t125723 = true := by
  decide +kernel
def t125722 : CertTree := (.conflictDup 1 3 3 5)
theorem t125722_ok : checkTreeNode 12 85 12 [1,4,11,9,6,7,0,2,8,0,3] [] [] t125722 = true := by
  decide +kernel
def t125721 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t125721_ok : checkTreeNode 12 85 12 [1,4,0,9,6,7,0,2,8,0,3] [11] [] t125721 = true := by
  decide +kernel
def t125720 : CertTree := (.advance 7 9 t163442)
theorem t125720_ok : checkTreeNode 12 85 12 [1,4,0,7,6,9,0,2,10,8,3] [] [] t125720 = true := by
  dsimp only [t125720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163442_ok]
  decide +kernel
def t125719 : CertTree := (.conflictDup 3 5 6 8)
theorem t125719_ok : checkTreeNode 12 85 12 [1,4,0,7,6,0,11,2,8,9,3] [] [] t125719 = true := by
  decide +kernel
def t125718 : CertTree := (.conflictDup 4 6 8 10)
theorem t125718_ok : checkTreeNode 12 85 12 [1,4,0,7,6,11,0,2,8,9,3] [] [] t125718 = true := by
  decide +kernel
def t125717 : CertTree := (.conflictDup 1 4 7 11)
theorem t125717_ok : checkTreeNode 12 85 12 [1,4,11,7,6,0,0,2,8,9,3] [] [] t125717 = true := by
  decide +kernel
def t125716 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t125716_ok : checkTreeNode 12 85 12 [1,4,0,7,6,0,0,2,8,9,3] [11] [] t125716 = true := by
  decide +kernel
def t125715 : CertTree := (.conflictDup 3 6 8 11)
theorem t125715_ok : checkTreeNode 12 85 12 [1,4,0,7,6,9,0,2,8,11,3] [] [] t125715 = true := by
  decide +kernel
def t125714 : CertTree := (.conflictDup 3 5 6 8)
theorem t125714_ok : checkTreeNode 12 85 12 [1,4,0,7,6,9,11,2,8,0,3] [] [] t125714 = true := by
  decide +kernel
def t125713 : CertTree := (.conflictDup 1 3 4 6)
theorem t125713_ok : checkTreeNode 12 85 12 [1,4,11,7,6,9,0,2,8,0,3] [] [] t125713 = true := by
  decide +kernel
def t125712 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t125712_ok : checkTreeNode 12 85 12 [1,4,0,7,6,9,0,2,8,0,3] [11] [] t125712 = true := by
  decide +kernel
def t88819 : CertTree := (.advance 6 8 t125761)
theorem t88819_ok : checkTreeNode 12 85 11 [1,4,0,0,6,8,9,2,0,7,3] [] [] t88819 = true := by
  dsimp only [t88819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125761_ok]
  decide +kernel
def t88818 : CertTree := (.branch false t125757 [(2,t125758),(6,t125759),(8,t125760)])
theorem t88818_ok : checkTreeNode 12 85 11 [1,4,0,9,6,8,0,2,0,7,3] [] [] t88818 = true := by
  dsimp only [t88818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125757_ok,t125758_ok,t125759_ok,t125760_ok]
  decide +kernel
def t88817 : CertTree := (.advance 7 9 t125756)
theorem t88817_ok : checkTreeNode 12 85 11 [1,4,0,8,6,0,0,2,9,7,3] [] [] t88817 = true := by
  dsimp only [t88817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125756_ok]
  decide +kernel
def t88816 : CertTree := (.branch false t125752 [(2,t125753),(6,t125754),(8,t125755)])
theorem t88816_ok : checkTreeNode 12 85 11 [1,4,0,8,6,9,0,2,0,7,3] [] [] t88816 = true := by
  dsimp only [t88816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125752_ok,t125753_ok,t125754_ok,t125755_ok]
  decide +kernel
def t88815 : CertTree := (.branch false t125748 [(3,t125749),(6,t125750),(8,t125751)])
theorem t88815_ok : checkTreeNode 12 85 11 [1,4,8,0,6,9,0,2,0,7,3] [] [] t88815 = true := by
  dsimp only [t88815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125748_ok,t125749_ok,t125750_ok,t125751_ok]
  decide +kernel
def t88814 : CertTree := (.branch false t125744 [(2,t125745),(3,t125746),(6,t125747)])
theorem t88814_ok : checkTreeNode 12 85 11 [1,4,0,0,6,8,0,2,7,10,3] [] [] t88814 = true := by
  dsimp only [t88814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125744_ok,t125745_ok,t125746_ok,t125747_ok]
  decide +kernel
def t88813 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t88813_ok : checkTreeNode 12 85 11 [1,4,0,0,6,8,10,2,7,0,3] [] [] t88813 = true := by
  decide +kernel
def t88812 : CertTree := (.branch false t125740 [(2,t125741),(6,t125742),(9,t125743)])
theorem t88812_ok : checkTreeNode 12 85 11 [1,4,0,10,6,8,0,2,7,0,3] [] [] t88812 = true := by
  dsimp only [t88812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125740_ok,t125741_ok,t125742_ok,t125743_ok]
  decide +kernel
def t88811 : CertTree := (.conflictDup 1 3 4 6)
theorem t88811_ok : checkTreeNode 12 85 11 [1,4,10,0,6,8,0,2,7,0,3] [] [] t88811 = true := by
  decide +kernel
def t88810 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t88810_ok : checkTreeNode 12 85 11 [1,4,0,0,6,8,0,2,7,0,3] [10] [] t88810 = true := by
  decide +kernel
def t88809 : CertTree := (.branch false t125736 [(2,t125737),(5,t125738),(6,t125739)])
theorem t88809_ok : checkTreeNode 12 85 11 [1,4,0,8,6,0,0,2,7,10,3] [] [] t88809 = true := by
  dsimp only [t88809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125736_ok,t125737_ok,t125738_ok,t125739_ok]
  decide +kernel
def t88808 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t88808_ok : checkTreeNode 12 85 11 [1,4,0,8,6,0,10,2,7,0,3] [] [] t88808 = true := by
  decide +kernel
def t88807 : CertTree := (.branch false t125732 [(2,t125733),(6,t125734),(9,t125735)])
theorem t88807_ok : checkTreeNode 12 85 11 [1,4,0,8,6,10,0,2,7,0,3] [] [] t88807 = true := by
  dsimp only [t88807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125732_ok,t125733_ok,t125734_ok,t125735_ok]
  decide +kernel
def t88806 : CertTree := (.conflictDup 1 3 3 5)
theorem t88806_ok : checkTreeNode 12 85 11 [1,4,10,8,6,0,0,2,7,0,3] [] [] t88806 = true := by
  decide +kernel
def t88805 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t88805_ok : checkTreeNode 12 85 11 [1,4,0,8,6,0,0,2,7,0,3] [10] [] t88805 = true := by
  decide +kernel
def t88804 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t88804_ok : checkTreeNode 12 85 11 [1,4,0,0,6,0,7,2,10,8,3] [] [] t88804 = true := by
  decide +kernel
def t88803 : CertTree := (.advance 9 11 t125731)
theorem t88803_ok : checkTreeNode 12 85 11 [1,4,0,0,6,10,7,2,0,8,3] [] [] t88803 = true := by
  dsimp only [t88803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125731_ok]
  decide +kernel
def t88802 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c8314418834518828c2),(1,p 0x5cb4a05a4e4c831439882c518828c2)] [])
theorem t88802_ok : checkTreeNode 12 85 11 [1,4,0,10,6,0,7,2,0,8,3] [] [] t88802 = true := by
  decide +kernel
def t88801 : CertTree := (.advance 9 11 t125730)
theorem t88801_ok : checkTreeNode 12 85 11 [1,4,10,0,6,0,7,2,0,8,3] [] [] t88801 = true := by
  dsimp only [t88801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125730_ok]
  decide +kernel
def t88800 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t88800_ok : checkTreeNode 12 85 11 [1,4,0,0,6,0,7,2,0,8,3] [10] [] t88800 = true := by
  decide +kernel
def t88799 : CertTree := (.conflictDup 0 3 9 11)
theorem t88799_ok : checkTreeNode 12 85 11 [1,4,8,0,6,0,7,2,0,10,3] [] [] t88799 = true := by
  decide +kernel
def t88798 : CertTree := (.conflictDup 1 3 7 9)
theorem t88798_ok : checkTreeNode 12 85 11 [1,4,8,0,6,0,7,2,10,0,3] [] [] t88798 = true := by
  decide +kernel
def t88797 : CertTree := (.dual 10004 [(667,p 0xbae5a502d2712930949478c41862083102),(1333,p 0x174c94a02108)] [])
theorem t88797_ok : checkTreeNode 12 85 11 [1,4,8,0,6,10,7,2,0,0,3] [] [] t88797 = true := by
  decide +kernel
def t88796 : CertTree := (.dual 10000 [(1250,p 0x175cb4a0524e4483143188),(1250,p 0xa528318c)] [])
theorem t88796_ok : checkTreeNode 12 85 11 [1,4,8,10,6,0,7,2,0,0,3] [] [] t88796 = true := by
  decide +kernel
def t88795 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t88795_ok : checkTreeNode 12 85 11 [1,4,8,0,6,0,7,2,0,0,3] [10] [] t88795 = true := by
  decide +kernel
def t88794 : CertTree := (.advance 9 11 t125729)
theorem t88794_ok : checkTreeNode 12 85 11 [1,4,0,9,6,7,0,2,10,8,3] [] [] t88794 = true := by
  dsimp only [t88794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125729_ok]
  decide +kernel
def t88793 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t88793_ok : checkTreeNode 12 85 11 [1,4,0,9,6,7,10,2,0,8,3] [] [] t88793 = true := by
  decide +kernel
def t88792 : CertTree := (.conflictDup 0 3 3 5)
theorem t88792_ok : checkTreeNode 12 85 11 [1,4,10,9,6,7,0,2,0,8,3] [] [] t88792 = true := by
  decide +kernel
def t88791 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88791_ok : checkTreeNode 12 85 11 [1,4,0,9,6,7,0,2,0,8,3] [10] [] t88791 = true := by
  decide +kernel
def t88790 : CertTree := (.branch false t125725 [(2,t125726),(3,t125727),(6,t125728)])
theorem t88790_ok : checkTreeNode 12 85 11 [1,4,0,0,6,7,0,2,8,9,3] [] [] t88790 = true := by
  dsimp only [t88790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125725_ok,t125726_ok,t125727_ok,t125728_ok]
  decide +kernel
def t88789 : CertTree := (.branch false t125721 [(2,t125722),(6,t125723),(9,t125724)])
theorem t88789_ok : checkTreeNode 12 85 11 [1,4,0,9,6,7,0,2,8,0,3] [] [] t88789 = true := by
  dsimp only [t88789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125721_ok,t125722_ok,t125723_ok,t125724_ok]
  decide +kernel
def t88788 : CertTree := (.conflictDup 7 9 9 11)
theorem t88788_ok : checkTreeNode 12 85 11 [1,4,0,8,6,7,0,2,10,9,3] [] [] t88788 = true := by
  decide +kernel
def t88787 : CertTree := (.conflictDup 6 8 9 11)
theorem t88787_ok : checkTreeNode 12 85 11 [1,4,0,8,6,7,10,2,0,9,3] [] [] t88787 = true := by
  decide +kernel
def t88786 : CertTree := (.conflictDup 1 3 3 5)
theorem t88786_ok : checkTreeNode 12 85 11 [1,4,10,8,6,7,0,2,0,9,3] [] [] t88786 = true := by
  decide +kernel
def t88785 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88785_ok : checkTreeNode 12 85 11 [1,4,0,8,6,7,0,2,0,9,3] [10] [] t88785 = true := by
  decide +kernel
def t88784 : CertTree := (.conflictDup 4 6 9 11)
theorem t88784_ok : checkTreeNode 12 85 11 [1,4,0,8,6,7,0,2,9,10,3] [] [] t88784 = true := by
  decide +kernel
def t88783 : CertTree := (.conflictDup 3 6 6 9)
theorem t88783_ok : checkTreeNode 12 85 11 [1,4,0,8,6,7,10,2,9,0,3] [] [] t88783 = true := by
  decide +kernel
def t88782 : CertTree := (.conflictDup 1 3 3 5)
theorem t88782_ok : checkTreeNode 12 85 11 [1,4,10,8,6,7,0,2,9,0,3] [] [] t88782 = true := by
  decide +kernel
def t88781 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t88781_ok : checkTreeNode 12 85 11 [1,4,0,8,6,7,0,2,9,0,3] [10] [] t88781 = true := by
  decide +kernel
def t88780 : CertTree := (.advance 9 11 t125720)
theorem t88780_ok : checkTreeNode 12 85 11 [1,4,0,7,6,9,0,2,10,8,3] [] [] t88780 = true := by
  dsimp only [t88780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125720_ok]
  decide +kernel
def t88779 : CertTree := (.dual 20 [(1,p 0xb96940b49c4a4c34518828c2),(1,p 0xb96940b49c4a4c2c518828c2)] [])
theorem t88779_ok : checkTreeNode 12 85 11 [1,4,0,7,6,9,10,2,0,8,3] [] [] t88779 = true := by
  decide +kernel
def t88778 : CertTree := (.conflictDup 0 3 4 6)
theorem t88778_ok : checkTreeNode 12 85 11 [1,4,10,7,6,9,0,2,0,8,3] [] [] t88778 = true := by
  decide +kernel
def t88777 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88777_ok : checkTreeNode 12 85 11 [1,4,0,7,6,9,0,2,0,8,3] [10] [] t88777 = true := by
  decide +kernel
def t88776 : CertTree := (.branch false t125716 [(2,t125717),(5,t125718),(6,t125719)])
theorem t88776_ok : checkTreeNode 12 85 11 [1,4,0,7,6,0,0,2,8,9,3] [] [] t88776 = true := by
  dsimp only [t88776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125716_ok,t125717_ok,t125718_ok,t125719_ok]
  decide +kernel
def t88775 : CertTree := (.branch false t125712 [(2,t125713),(6,t125714),(9,t125715)])
theorem t88775_ok : checkTreeNode 12 85 11 [1,4,0,7,6,9,0,2,8,0,3] [] [] t88775 = true := by
  dsimp only [t88775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125712_ok,t125713_ok,t125714_ok,t125715_ok]
  decide +kernel
def t88774 : CertTree := (.conflictDup 7 9 9 11)
theorem t88774_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,0,2,10,9,3] [] [] t88774 = true := by
  decide +kernel
def t88773 : CertTree := (.conflictDup 6 8 9 11)
theorem t88773_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,10,2,0,9,3] [] [] t88773 = true := by
  decide +kernel
def t88772 : CertTree := (.conflictDup 1 3 4 6)
theorem t88772_ok : checkTreeNode 12 85 11 [1,4,10,7,6,8,0,2,0,9,3] [] [] t88772 = true := by
  decide +kernel
def t88771 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88771_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,0,2,0,9,3] [10] [] t88771 = true := by
  decide +kernel
def t88770 : CertTree := (.conflictDup 3 5 9 11)
theorem t88770_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,0,2,9,10,3] [] [] t88770 = true := by
  decide +kernel
def t88769 : CertTree := (.conflictDup 3 6 6 9)
theorem t88769_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,10,2,9,0,3] [] [] t88769 = true := by
  decide +kernel
def t88768 : CertTree := (.conflictDup 1 3 4 6)
theorem t88768_ok : checkTreeNode 12 85 11 [1,4,10,7,6,8,0,2,9,0,3] [] [] t88768 = true := by
  decide +kernel
def t88767 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t88767_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,0,2,9,0,3] [10] [] t88767 = true := by
  decide +kernel
def t52797 : CertTree := (.dual 10000 [(3333,p 0x88e730b1c318818c2),(3334,p 0x2108)] [])
theorem t52797_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,0,2,9,7,3] [] [] t52797 = true := by
  decide +kernel
def t52796 : CertTree := (.advance 9 11 t88819)
theorem t52796_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,9,2,0,7,3] [] [] t52796 = true := by
  dsimp only [t52796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88819_ok]
  decide +kernel
def t52795 : CertTree := (.advance 9 11 t88818)
theorem t52795_ok : checkTreeNode 12 85 10 [1,4,0,9,6,8,0,2,0,7,3] [] [] t52795 = true := by
  dsimp only [t52795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88818_ok]
  decide +kernel
def t52794 : CertTree := (.conflictDup 0 3 4 6)
theorem t52794_ok : checkTreeNode 12 85 10 [1,4,9,0,6,8,0,2,0,7,3] [] [] t52794 = true := by
  decide +kernel
def t52793 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t52793_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,0,2,0,7,3] [9] [] t52793 = true := by
  decide +kernel
def t52792 : CertTree := (.advance 9 11 t88817)
theorem t52792_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,0,2,9,7,3] [] [] t52792 = true := by
  dsimp only [t52792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88817_ok]
  decide +kernel
def t52791 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t52791_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,9,2,0,7,3] [] [] t52791 = true := by
  decide +kernel
def t52790 : CertTree := (.advance 9 11 t88816)
theorem t52790_ok : checkTreeNode 12 85 10 [1,4,0,8,6,9,0,2,0,7,3] [] [] t52790 = true := by
  dsimp only [t52790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88816_ok]
  decide +kernel
def t52789 : CertTree := (.conflictDup 0 3 3 5)
theorem t52789_ok : checkTreeNode 12 85 10 [1,4,9,8,6,0,0,2,0,7,3] [] [] t52789 = true := by
  decide +kernel
def t52788 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t52788_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,0,2,0,7,3] [9] [] t52788 = true := by
  decide +kernel
def t52787 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t52787_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,0,2,9,7,3] [] [] t52787 = true := by
  decide +kernel
def t52786 : CertTree := (.dual 2 [(1,p 0x99294063182108),(1,p 0x63182108)] [])
theorem t52786_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,9,2,0,7,3] [] [] t52786 = true := by
  decide +kernel
def t52785 : CertTree := (.advance 9 11 t88815)
theorem t52785_ok : checkTreeNode 12 85 10 [1,4,8,0,6,9,0,2,0,7,3] [] [] t52785 = true := by
  dsimp only [t52785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88815_ok]
  decide +kernel
def t52784 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t52784_ok : checkTreeNode 12 85 10 [1,4,8,9,6,0,0,2,0,7,3] [] [] t52784 = true := by
  decide +kernel
def t52783 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t52783_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,0,2,0,7,3] [9] [] t52783 = true := by
  decide +kernel
def t52782 : CertTree := (.branch false t88810 [(2,t88811),(3,t88812),(6,t88813),(9,t88814)])
theorem t52782_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,0,2,7,0,3] [] [] t52782 = true := by
  dsimp only [t52782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88810_ok,t88811_ok,t88812_ok,t88813_ok,t88814_ok]
  decide +kernel
def t52781 : CertTree := (.branch false t88805 [(2,t88806),(5,t88807),(6,t88808),(9,t88809)])
theorem t52781_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,0,2,7,0,3] [] [] t52781 = true := by
  dsimp only [t52781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88805_ok,t88806_ok,t88807_ok,t88808_ok,t88809_ok]
  decide +kernel
def t52780 : CertTree := (.branch false t88800 [(2,t88801),(3,t88802),(5,t88803),(8,t88804)])
theorem t52780_ok : checkTreeNode 12 85 10 [1,4,0,0,6,0,7,2,0,8,3] [] [] t52780 = true := by
  dsimp only [t52780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88800_ok,t88801_ok,t88802_ok,t88803_ok,t88804_ok]
  decide +kernel
def t52779 : CertTree := (.branch false t88795 [(3,t88796),(5,t88797),(8,t88798),(9,t88799)])
theorem t52779_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,7,2,0,0,3] [] [] t52779 = true := by
  dsimp only [t52779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88795_ok,t88796_ok,t88797_ok,t88798_ok,t88799_ok]
  decide +kernel
def t52778 : CertTree := (.conflictDup 7 9 9 11)
theorem t52778_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,0,2,9,8,3] [] [] t52778 = true := by
  decide +kernel
def t52777 : CertTree := (.conflictDup 6 8 9 11)
theorem t52777_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,9,2,0,8,3] [] [] t52777 = true := by
  decide +kernel
def t52776 : CertTree := (.branch false t88791 [(2,t88792),(6,t88793),(8,t88794)])
theorem t52776_ok : checkTreeNode 12 85 10 [1,4,0,9,6,7,0,2,0,8,3] [] [] t52776 = true := by
  dsimp only [t52776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88791_ok,t88792_ok,t88793_ok,t88794_ok]
  decide +kernel
def t52775 : CertTree := (.conflictDup 1 3 4 6)
theorem t52775_ok : checkTreeNode 12 85 10 [1,4,9,0,6,7,0,2,0,8,3] [] [] t52775 = true := by
  decide +kernel
def t52774 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t52774_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,0,2,0,8,3] [9] [] t52774 = true := by
  decide +kernel
def t52773 : CertTree := (.advance 7 9 t88790)
theorem t52773_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,0,2,8,9,3] [] [] t52773 = true := by
  dsimp only [t52773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88790_ok]
  decide +kernel
def t52772 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t52772_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,9,2,8,0,3] [] [] t52772 = true := by
  decide +kernel
def t52771 : CertTree := (.advance 7 9 t88789)
theorem t52771_ok : checkTreeNode 12 85 10 [1,4,0,9,6,7,0,2,8,0,3] [] [] t52771 = true := by
  dsimp only [t52771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88789_ok]
  decide +kernel
def t52770 : CertTree := (.conflictDup 1 3 4 6)
theorem t52770_ok : checkTreeNode 12 85 10 [1,4,9,0,6,7,0,2,8,0,3] [] [] t52770 = true := by
  decide +kernel
def t52769 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t52769_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,0,2,8,0,3] [9] [] t52769 = true := by
  decide +kernel
def t52768 : CertTree := (.branch false t88785 [(2,t88786),(6,t88787),(8,t88788)])
theorem t52768_ok : checkTreeNode 12 85 10 [1,4,0,8,6,7,0,2,0,9,3] [] [] t52768 = true := by
  dsimp only [t52768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88785_ok,t88786_ok,t88787_ok,t88788_ok]
  decide +kernel
def t52767 : CertTree := (.branch false t88781 [(2,t88782),(6,t88783),(9,t88784)])
theorem t52767_ok : checkTreeNode 12 85 10 [1,4,0,8,6,7,0,2,9,0,3] [] [] t52767 = true := by
  dsimp only [t52767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88781_ok,t88782_ok,t88783_ok,t88784_ok]
  decide +kernel
def t52766 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t52766_ok : checkTreeNode 12 85 10 [1,4,0,8,6,7,9,2,0,0,3] [] [] t52766 = true := by
  decide +kernel
def t52765 : CertTree := (.conflictDup 1 3 4 6)
theorem t52765_ok : checkTreeNode 12 85 10 [1,4,9,8,6,7,0,2,0,0,3] [] [] t52765 = true := by
  decide +kernel
def t52764 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t52764_ok : checkTreeNode 12 85 10 [1,4,0,8,6,7,0,2,0,0,3] [9] [] t52764 = true := by
  decide +kernel
def t52763 : CertTree := (.conflictDup 7 9 9 11)
theorem t52763_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,0,2,9,8,3] [] [] t52763 = true := by
  decide +kernel
def t52762 : CertTree := (.conflictDup 6 8 9 11)
theorem t52762_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,9,2,0,8,3] [] [] t52762 = true := by
  decide +kernel
def t52761 : CertTree := (.branch false t88777 [(2,t88778),(6,t88779),(8,t88780)])
theorem t52761_ok : checkTreeNode 12 85 10 [1,4,0,7,6,9,0,2,0,8,3] [] [] t52761 = true := by
  dsimp only [t52761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88777_ok,t88778_ok,t88779_ok,t88780_ok]
  decide +kernel
def t52760 : CertTree := (.conflictDup 1 3 3 5)
theorem t52760_ok : checkTreeNode 12 85 10 [1,4,9,7,6,0,0,2,0,8,3] [] [] t52760 = true := by
  decide +kernel
def t52759 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t52759_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,0,2,0,8,3] [9] [] t52759 = true := by
  decide +kernel
def t52758 : CertTree := (.advance 7 9 t88776)
theorem t52758_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,0,2,8,9,3] [] [] t52758 = true := by
  dsimp only [t52758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88776_ok]
  decide +kernel
def t52757 : CertTree := (.dual 10001 [(417,p 0xb96a48b5205a8e4c8314398834518828c2),(833,p 0x5cb5245a902d4726418a2c418820c2)] [])
theorem t52757_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,9,2,8,0,3] [] [] t52757 = true := by
  decide +kernel
def t52756 : CertTree := (.advance 7 9 t88775)
theorem t52756_ok : checkTreeNode 12 85 10 [1,4,0,7,6,9,0,2,8,0,3] [] [] t52756 = true := by
  dsimp only [t52756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88775_ok]
  decide +kernel
def t52755 : CertTree := (.conflictDup 1 3 3 5)
theorem t52755_ok : checkTreeNode 12 85 10 [1,4,9,7,6,0,0,2,8,0,3] [] [] t52755 = true := by
  decide +kernel
def t52754 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t52754_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,0,2,8,0,3] [9] [] t52754 = true := by
  decide +kernel
def t52753 : CertTree := (.branch false t88771 [(2,t88772),(6,t88773),(8,t88774)])
theorem t52753_ok : checkTreeNode 12 85 10 [1,4,0,7,6,8,0,2,0,9,3] [] [] t52753 = true := by
  dsimp only [t52753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88771_ok,t88772_ok,t88773_ok,t88774_ok]
  decide +kernel
def t52752 : CertTree := (.branch false t88767 [(2,t88768),(6,t88769),(9,t88770)])
theorem t52752_ok : checkTreeNode 12 85 10 [1,4,0,7,6,8,0,2,9,0,3] [] [] t52752 = true := by
  dsimp only [t52752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88767_ok,t88768_ok,t88769_ok,t88770_ok]
  decide +kernel
def t52751 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t52751_ok : checkTreeNode 12 85 10 [1,4,0,7,6,8,9,2,0,0,3] [] [] t52751 = true := by
  decide +kernel
def t52750 : CertTree := (.conflictDup 0 3 4 6)
theorem t52750_ok : checkTreeNode 12 85 10 [1,4,9,7,6,8,0,2,0,0,3] [] [] t52750 = true := by
  decide +kernel
def t52749 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t52749_ok : checkTreeNode 12 85 10 [1,4,0,7,6,8,0,2,0,0,3] [9] [] t52749 = true := by
  decide +kernel
def t52748 : CertTree := (.conflictDup 0 3 9 11)
theorem t52748_ok : checkTreeNode 12 85 10 [1,4,7,0,6,8,0,2,0,9,3] [] [] t52748 = true := by
  decide +kernel
def t52747 : CertTree := (.conflictDup 1 3 7 9)
theorem t52747_ok : checkTreeNode 12 85 10 [1,4,7,0,6,8,0,2,9,0,3] [] [] t52747 = true := by
  decide +kernel
def t52746 : CertTree := (.conflictDup 1 3 6 8)
theorem t52746_ok : checkTreeNode 12 85 10 [1,4,7,0,6,8,9,2,0,0,3] [] [] t52746 = true := by
  decide +kernel
def t52745 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t52745_ok : checkTreeNode 12 85 10 [1,4,7,9,6,8,0,2,0,0,3] [] [] t52745 = true := by
  decide +kernel
def t52744 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t52744_ok : checkTreeNode 12 85 10 [1,4,7,0,6,8,0,2,0,0,3] [9] [] t52744 = true := by
  decide +kernel
def t27918 : CertTree := (.conflictDup 7 9 9 11)
theorem t27918_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,0,2,8,7,3] [] [] t27918 = true := by
  decide +kernel
def t27917 : CertTree := (.conflictDup 6 8 9 11)
theorem t27917_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,8,2,0,7,3] [] [] t27917 = true := by
  decide +kernel
def t27916 : CertTree := (.branch false t52793 [(2,t52794),(3,t52795),(6,t52796),(8,t52797)])
theorem t27916_ok : checkTreeNode 12 85 9 [1,4,0,0,6,8,0,2,0,7,3] [] [] t27916 = true := by
  dsimp only [t27916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52793_ok,t52794_ok,t52795_ok,t52796_ok,t52797_ok]
  decide +kernel
def t27915 : CertTree := (.branch false t52788 [(2,t52789),(5,t52790),(6,t52791),(8,t52792)])
theorem t27915_ok : checkTreeNode 12 85 9 [1,4,0,8,6,0,0,2,0,7,3] [] [] t27915 = true := by
  dsimp only [t27915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52788_ok,t52789_ok,t52790_ok,t52791_ok,t52792_ok]
  decide +kernel
def t27914 : CertTree := (.branch false t52783 [(3,t52784),(5,t52785),(6,t52786),(8,t52787)])
theorem t27914_ok : checkTreeNode 12 85 9 [1,4,8,0,6,0,0,2,0,7,3] [] [] t27914 = true := by
  dsimp only [t27914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52783_ok,t52784_ok,t52785_ok,t52786_ok,t52787_ok]
  decide +kernel
def t27913 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t27913_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,0,2,0,7,3] [8] [] t27913 = true := by
  decide +kernel
def t27912 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t27912_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,0,2,7,8,3] [] [] t27912 = true := by
  decide +kernel
def t27911 : CertTree := (.dual 10 [(1,p 0x172d4916a40b51c992628f2c518828c2),(1,p 0xa52818c6),(1,p 0x5294)] [])
theorem t27911_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,8,2,7,0,3] [] [] t27911 = true := by
  decide +kernel
def t27910 : CertTree := (.advance 7 9 t52782)
theorem t27910_ok : checkTreeNode 12 85 9 [1,4,0,0,6,8,0,2,7,0,3] [] [] t27910 = true := by
  dsimp only [t27910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52782_ok]
  decide +kernel
def t27909 : CertTree := (.advance 7 9 t52781)
theorem t27909_ok : checkTreeNode 12 85 9 [1,4,0,8,6,0,0,2,7,0,3] [] [] t27909 = true := by
  dsimp only [t27909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52781_ok]
  decide +kernel
def t27908 : CertTree := (.dual 20 [(2,p 0x172d4916a4154c831468a41852082902),(1,p 0x172d4916a4113463142908),(2,p 0x318c)] [])
theorem t27908_ok : checkTreeNode 12 85 9 [1,4,8,0,6,0,0,2,7,0,3] [] [] t27908 = true := by
  decide +kernel
def t27907 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t27907_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,0,2,7,0,3] [8] [] t27907 = true := by
  decide +kernel
def t27906 : CertTree := (.advance 6 8 t52780)
theorem t27906_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,7,2,0,8,3] [] [] t27906 = true := by
  dsimp only [t27906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52780_ok]
  decide +kernel
def t27905 : CertTree := (.dual 10 [(1,p 0x172d4916a40b51c992628f2c518828c2),(1,p 0xa52818c6),(1,p 0x5294)] [])
theorem t27905_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,7,2,8,0,3] [] [] t27905 = true := by
  decide +kernel
def t27904 : CertTree := (.dual 10000 [(149,p 0x175cb4a05a4e2d261292913c618830c2),(299,p 0x175cb4a05a4e2d2612929134518828c2),(149,p 0x175cb4a05a4e292612929134518828c2),(1194,p 0x2e992940b1c318818c2)] [])
theorem t27904_ok : checkTreeNode 12 85 9 [1,4,0,0,6,8,7,2,0,0,3] [] [] t27904 = true := by
  decide +kernel
def t27903 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t27903_ok : checkTreeNode 12 85 9 [1,4,0,8,6,0,7,2,0,0,3] [] [] t27903 = true := by
  decide +kernel
def t27902 : CertTree := (.advance 6 8 t52779)
theorem t27902_ok : checkTreeNode 12 85 9 [1,4,8,0,6,0,7,2,0,0,3] [] [] t27902 = true := by
  dsimp only [t27902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52779_ok]
  decide +kernel
def t27901 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t27901_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,7,2,0,0,3] [8] [] t27901 = true := by
  decide +kernel
def t27900 : CertTree := (.branch false t52774 [(2,t52775),(3,t52776),(6,t52777),(8,t52778)])
theorem t27900_ok : checkTreeNode 12 85 9 [1,4,0,0,6,7,0,2,0,8,3] [] [] t27900 = true := by
  dsimp only [t27900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52774_ok,t52775_ok,t52776_ok,t52777_ok,t52778_ok]
  decide +kernel
def t27899 : CertTree := (.branch false t52769 [(2,t52770),(3,t52771),(6,t52772),(9,t52773)])
theorem t27899_ok : checkTreeNode 12 85 9 [1,4,0,0,6,7,0,2,8,0,3] [] [] t27899 = true := by
  dsimp only [t27899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52769_ok,t52770_ok,t52771_ok,t52772_ok,t52773_ok]
  decide +kernel
def t27898 : CertTree := (.dual 10000 [(149,p 0x175cb4a05a4e2d261292913c618830c2),(299,p 0x175cb4a05a4e2d2612929134518828c2),(149,p 0x175cb4a05a4e292612929134518828c2),(1194,p 0x2e992940b1c318818c2)] [])
theorem t27898_ok : checkTreeNode 12 85 9 [1,4,0,0,6,7,8,2,0,0,3] [] [] t27898 = true := by
  decide +kernel
def t27897 : CertTree := (.branch false t52764 [(2,t52765),(6,t52766),(8,t52767),(9,t52768)])
theorem t27897_ok : checkTreeNode 12 85 9 [1,4,0,8,6,7,0,2,0,0,3] [] [] t27897 = true := by
  dsimp only [t27897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52764_ok,t52765_ok,t52766_ok,t52767_ok,t52768_ok]
  decide +kernel
def t27896 : CertTree := (.conflictDup 0 3 4 6)
theorem t27896_ok : checkTreeNode 12 85 9 [1,4,8,0,6,7,0,2,0,0,3] [] [] t27896 = true := by
  decide +kernel
def t27895 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t27895_ok : checkTreeNode 12 85 9 [1,4,0,0,6,7,0,2,0,0,3] [8] [] t27895 = true := by
  decide +kernel
def t27894 : CertTree := (.branch false t52759 [(2,t52760),(5,t52761),(6,t52762),(8,t52763)])
theorem t27894_ok : checkTreeNode 12 85 9 [1,4,0,7,6,0,0,2,0,8,3] [] [] t27894 = true := by
  dsimp only [t27894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52759_ok,t52760_ok,t52761_ok,t52762_ok,t52763_ok]
  decide +kernel
def t27893 : CertTree := (.branch false t52754 [(2,t52755),(5,t52756),(6,t52757),(9,t52758)])
theorem t27893_ok : checkTreeNode 12 85 9 [1,4,0,7,6,0,0,2,8,0,3] [] [] t27893 = true := by
  dsimp only [t27893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52754_ok,t52755_ok,t52756_ok,t52757_ok,t52758_ok]
  decide +kernel
def t27892 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t27892_ok : checkTreeNode 12 85 9 [1,4,0,7,6,0,8,2,0,0,3] [] [] t27892 = true := by
  decide +kernel
def t27891 : CertTree := (.branch false t52749 [(2,t52750),(6,t52751),(8,t52752),(9,t52753)])
theorem t27891_ok : checkTreeNode 12 85 9 [1,4,0,7,6,8,0,2,0,0,3] [] [] t27891 = true := by
  dsimp only [t27891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52749_ok,t52750_ok,t52751_ok,t52752_ok,t52753_ok]
  decide +kernel
def t27890 : CertTree := (.conflictDup 0 3 3 5)
theorem t27890_ok : checkTreeNode 12 85 9 [1,4,8,7,6,0,0,2,0,0,3] [] [] t27890 = true := by
  decide +kernel
def t27889 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t27889_ok : checkTreeNode 12 85 9 [1,4,0,7,6,0,0,2,0,0,3] [8] [] t27889 = true := by
  decide +kernel
def t27888 : CertTree := (.conflictDup 1 3 9 11)
theorem t27888_ok : checkTreeNode 12 85 9 [1,4,7,0,6,0,0,2,0,8,3] [] [] t27888 = true := by
  decide +kernel
def t27887 : CertTree := (.dual 9998 [(588,p 0x172d4916a4134c831468a41852082902),(588,p 0x172d4916a41344631458a41842082102),(1177,p 0x16a5113463142108),(588,p 0xa528318c)] [])
theorem t27887_ok : checkTreeNode 12 85 9 [1,4,7,0,6,0,0,2,8,0,3] [] [] t27887 = true := by
  decide +kernel
def t27886 : CertTree := (.dual 9 [(1,p 0x175cb4a0524e4c831468a41852082902),(1,p 0xb528318c)] [])
theorem t27886_ok : checkTreeNode 12 85 9 [1,4,7,0,6,0,8,2,0,0,3] [] [] t27886 = true := by
  decide +kernel
def t27885 : CertTree := (.branch false t52744 [(3,t52745),(6,t52746),(8,t52747),(9,t52748)])
theorem t27885_ok : checkTreeNode 12 85 9 [1,4,7,0,6,8,0,2,0,0,3] [] [] t27885 = true := by
  dsimp only [t27885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52744_ok,t52745_ok,t52746_ok,t52747_ok,t52748_ok]
  decide +kernel
def t27884 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t27884_ok : checkTreeNode 12 85 9 [1,4,7,8,6,0,0,2,0,0,3] [] [] t27884 = true := by
  decide +kernel
def t27883 : CertTree := (.dual 48 [(2,p 0x2eb9694174c831478c41852082902),(1,p 0x2eb96941344731468a41842082102),(2,p 0x2eb96941144731468841842082102),(3,p 0xb9694913c63142908),(1,p 0x5a943c63182108)] [])
theorem t27883_ok : checkTreeNode 12 85 9 [1,4,7,0,6,0,0,2,0,0,3] [8] [] t27883 = true := by
  decide +kernel
def t14057 : CertTree := (.branch false t27913 [(2,t27914),(3,t27915),(5,t27916),(6,t27917),(8,t27918)])
theorem t14057_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,0,2,0,7,3] [] [] t14057 = true := by
  dsimp only [t14057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27913_ok,t27914_ok,t27915_ok,t27916_ok,t27917_ok,t27918_ok]
  decide +kernel
def t14056 : CertTree := (.branch false t27907 [(2,t27908),(3,t27909),(5,t27910),(6,t27911),(9,t27912)])
theorem t14056_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,0,2,7,0,3] [] [] t14056 = true := by
  dsimp only [t14056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27907_ok,t27908_ok,t27909_ok,t27910_ok,t27911_ok,t27912_ok]
  decide +kernel
def t14055 : CertTree := (.branch false t27901 [(2,t27902),(3,t27903),(5,t27904),(8,t27905),(9,t27906)])
theorem t14055_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,7,2,0,0,3] [] [] t14055 = true := by
  dsimp only [t14055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27901_ok,t27902_ok,t27903_ok,t27904_ok,t27905_ok,t27906_ok]
  decide +kernel
def t14054 : CertTree := (.branch false t27895 [(2,t27896),(3,t27897),(6,t27898),(8,t27899),(9,t27900)])
theorem t14054_ok : checkTreeNode 12 85 8 [1,4,0,0,6,7,0,2,0,0,3] [] [] t14054 = true := by
  dsimp only [t14054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27895_ok,t27896_ok,t27897_ok,t27898_ok,t27899_ok,t27900_ok]
  decide +kernel
def t14053 : CertTree := (.branch false t27889 [(2,t27890),(5,t27891),(6,t27892),(8,t27893),(9,t27894)])
theorem t14053_ok : checkTreeNode 12 85 8 [1,4,0,7,6,0,0,2,0,0,3] [] [] t14053 = true := by
  dsimp only [t14053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27889_ok,t27890_ok,t27891_ok,t27892_ok,t27893_ok,t27894_ok]
  decide +kernel
def t14052 : CertTree := (.branch false t27883 [(3,t27884),(5,t27885),(6,t27886),(8,t27887),(9,t27888)])
theorem t14052_ok : checkTreeNode 12 85 8 [1,4,7,0,6,0,0,2,0,0,3] [] [] t14052 = true := by
  dsimp only [t14052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27883_ok,t27884_ok,t27885_ok,t27886_ok,t27887_ok,t27888_ok]
  decide +kernel
def t14051 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t14051_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,0,2,0,0,3] [7] [] t14051 = true := by
  decide +kernel
def t6442 : CertTree := (.branch false t14051 [(2,t14052),(3,t14053),(5,t14054),(6,t14055),(8,t14056),(9,t14057)])
theorem t6442_ok : checkTreeNode 12 85 7 [1,4,0,0,6,0,0,2,0,0,3] [] [] t6442 = true := by
  dsimp only [t6442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14051_ok,t14052_ok,t14053_ok,t14054_ok,t14055_ok,t14056_ok,t14057_ok]
  decide +kernel
end Pure12L85
