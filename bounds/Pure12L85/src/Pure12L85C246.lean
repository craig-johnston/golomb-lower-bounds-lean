import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210383 : CertTree := (.conflictDup 2 5 7 11)
theorem t210383_ok : checkTreeNode 12 85 17 [1,9,14,7,12,3,5,16,11,2,4] [] [] t210383 = true := by
  decide +kernel
def t210382 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t210382_ok : checkTreeNode 12 85 17 [1,9,14,7,12,3,5,0,11,2,4] [16] [] t210382 = true := by
  decide +kernel
def t208802 : CertTree := (.branch false t210382 [(7,t210383)])
theorem t208802_ok : checkTreeNode 12 85 16 [1,9,14,7,12,3,5,0,11,2,4] [] [] t208802 = true := by
  dsimp only [t208802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210382_ok,t210383_ok]
  decide +kernel
def t203412 : CertTree := (.conflictDup 3 7 7 10)
theorem t203412_ok : checkTreeNode 12 85 15 [1,9,0,7,12,3,5,14,11,2,4] [] [] t203412 = true := by
  decide +kernel
def t203411 : CertTree := (.advance 4 6 t208802)
theorem t203411_ok : checkTreeNode 12 85 15 [1,9,14,7,12,3,5,0,11,2,4] [] [] t203411 = true := by
  dsimp only [t203411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208802_ok]
  decide +kernel
def t203410 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203410_ok : checkTreeNode 12 85 15 [1,9,0,7,12,3,5,0,11,2,4] [14] [] t203410 = true := by
  decide +kernel
def t203409 : CertTree := (.conflictDup 2 4 6 8)
theorem t203409_ok : checkTreeNode 12 85 15 [1,9,12,7,0,3,5,14,11,2,4] [] [] t203409 = true := by
  decide +kernel
def t203408 : CertTree := (.conflictDup 4 6 8 11)
theorem t203408_ok : checkTreeNode 12 85 15 [1,9,12,7,14,3,5,0,11,2,4] [] [] t203408 = true := by
  decide +kernel
def t203407 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t203407_ok : checkTreeNode 12 85 15 [1,9,12,7,0,3,5,0,11,2,4] [14] [] t203407 = true := by
  decide +kernel
def t203406 : CertTree := (.conflictDup 1 4 7 11)
theorem t203406_ok : checkTreeNode 12 85 15 [1,12,7,10,0,3,5,14,9,2,4] [] [] t203406 = true := by
  decide +kernel
def t203405 : CertTree := (.conflictDup 2 4 4 6)
theorem t203405_ok : checkTreeNode 12 85 15 [1,12,7,10,14,3,5,0,9,2,4] [] [] t203405 = true := by
  decide +kernel
def t203404 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t203404_ok : checkTreeNode 12 85 15 [1,12,7,10,0,3,5,0,9,2,4] [14] [] t203404 = true := by
  decide +kernel
def t190765 : CertTree := (.conflictDup 6 8 8 11)
theorem t190765_ok : checkTreeNode 12 85 14 [1,10,9,7,0,3,5,13,12,2,4] [] [] t190765 = true := by
  decide +kernel
def t190764 : CertTree := (.conflictDup 2 4 4 6)
theorem t190764_ok : checkTreeNode 12 85 14 [1,10,9,7,13,3,5,0,12,2,4] [] [] t190764 = true := by
  decide +kernel
def t190763 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t190763_ok : checkTreeNode 12 85 14 [1,10,9,7,0,3,5,0,12,2,4] [13] [] t190763 = true := by
  decide +kernel
def t190762 : CertTree := (.branch false t203410 [(2,t203411),(7,t203412)])
theorem t190762_ok : checkTreeNode 12 85 14 [1,9,0,7,12,3,5,0,11,2,4] [] [] t190762 = true := by
  dsimp only [t190762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203410_ok,t203411_ok,t203412_ok]
  decide +kernel
def t190761 : CertTree := (.branch false t203407 [(4,t203408),(7,t203409)])
theorem t190761_ok : checkTreeNode 12 85 14 [1,9,12,7,0,3,5,0,11,2,4] [] [] t190761 = true := by
  dsimp only [t190761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203407_ok,t203408_ok,t203409_ok]
  decide +kernel
def t190760 : CertTree := (.branch false t203404 [(4,t203405),(7,t203406)])
theorem t190760_ok : checkTreeNode 12 85 14 [1,12,7,10,0,3,5,0,9,2,4] [] [] t190760 = true := by
  dsimp only [t190760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203404_ok,t203405_ok,t203406_ok]
  decide +kernel
def t190759 : CertTree := (.conflictDup 3 6 8 11)
theorem t190759_ok : checkTreeNode 12 85 14 [1,9,12,11,5,3,0,7,13,2,4] [] [] t190759 = true := by
  decide +kernel
def t190758 : CertTree := (.conflictDup 2 4 5 8)
theorem t190758_ok : checkTreeNode 12 85 14 [1,9,12,11,5,3,13,7,0,2,4] [] [] t190758 = true := by
  decide +kernel
def t190757 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t190757_ok : checkTreeNode 12 85 14 [1,9,12,11,5,3,0,7,0,2,4] [13] [] t190757 = true := by
  decide +kernel
def t190756 : CertTree := (.conflictDup 5 7 8 10)
theorem t190756_ok : checkTreeNode 12 85 14 [1,10,7,0,5,3,12,9,13,2,4] [] [] t190756 = true := by
  decide +kernel
def t190755 : CertTree := (.conflictDup 3 6 6 8)
theorem t190755_ok : checkTreeNode 12 85 14 [1,10,7,13,5,3,12,9,0,2,4] [] [] t190755 = true := by
  decide +kernel
def t190754 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t190754_ok : checkTreeNode 12 85 14 [1,10,7,0,5,3,12,9,0,2,4] [13] [] t190754 = true := by
  decide +kernel
def t190753 : CertTree := (.conflictDup 1 3 5 7)
theorem t190753_ok : checkTreeNode 12 85 14 [1,9,7,0,5,3,13,11,12,2,4] [] [] t190753 = true := by
  decide +kernel
def t190752 : CertTree := (.conflictDup 3 5 8 11)
theorem t190752_ok : checkTreeNode 12 85 14 [1,9,7,13,5,3,0,11,12,2,4] [] [] t190752 = true := by
  decide +kernel
def t190751 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t190751_ok : checkTreeNode 12 85 14 [1,9,7,0,5,3,0,11,12,2,4] [13] [] t190751 = true := by
  decide +kernel
def t190750 : CertTree := (.conflictDup 5 7 8 10)
theorem t190750_ok : checkTreeNode 12 85 14 [1,9,7,0,5,3,12,11,13,2,4] [] [] t190750 = true := by
  decide +kernel
def t190749 : CertTree := (.conflictDup 2 4 4 7)
theorem t190749_ok : checkTreeNode 12 85 14 [1,9,7,13,5,3,12,11,0,2,4] [] [] t190749 = true := by
  decide +kernel
def t190748 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t190748_ok : checkTreeNode 12 85 14 [1,9,7,0,5,3,12,11,0,2,4] [13] [] t190748 = true := by
  decide +kernel
def t190747 : CertTree := (.conflictDup 4 7 8 11)
theorem t190747_ok : checkTreeNode 12 85 14 [1,9,7,0,5,3,11,12,13,2,4] [] [] t190747 = true := by
  decide +kernel
def t190746 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t190746_ok : checkTreeNode 12 85 14 [1,9,7,13,5,3,11,12,0,2,4] [] [] t190746 = true := by
  decide +kernel
def t190745 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t190745_ok : checkTreeNode 12 85 14 [1,9,7,0,5,3,11,12,0,2,4] [13] [] t190745 = true := by
  decide +kernel
def t165653 : CertTree := (.branch false t190763 [(4,t190764),(7,t190765)])
theorem t165653_ok : checkTreeNode 12 85 13 [1,10,9,7,0,3,5,0,12,2,4] [] [] t165653 = true := by
  dsimp only [t165653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190763_ok,t190764_ok,t190765_ok]
  decide +kernel
def t165652 : CertTree := (.conflictDup 0 3 5 8)
theorem t165652_ok : checkTreeNode 12 85 13 [1,10,9,7,0,3,5,12,0,2,4] [] [] t165652 = true := by
  decide +kernel
def t165651 : CertTree := (.conflictDup 0 3 4 7)
theorem t165651_ok : checkTreeNode 12 85 13 [1,10,9,7,12,3,5,0,0,2,4] [] [] t165651 = true := by
  decide +kernel
def t165650 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t165650_ok : checkTreeNode 12 85 13 [1,10,9,7,0,3,5,0,0,2,4] [12] [] t165650 = true := by
  decide +kernel
def t165649 : CertTree := (.conflictDup 6 8 8 11)
theorem t165649_ok : checkTreeNode 12 85 13 [1,9,0,7,0,3,5,12,11,2,4] [] [] t165649 = true := by
  decide +kernel
def t165648 : CertTree := (.advance 8 10 t190762)
theorem t165648_ok : checkTreeNode 12 85 13 [1,9,0,7,12,3,5,0,11,2,4] [] [] t165648 = true := by
  dsimp only [t165648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190762_ok]
  decide +kernel
def t165647 : CertTree := (.advance 8 10 t190761)
theorem t165647_ok : checkTreeNode 12 85 13 [1,9,12,7,0,3,5,0,11,2,4] [] [] t165647 = true := by
  dsimp only [t165647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190761_ok]
  decide +kernel
def t165646 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t165646_ok : checkTreeNode 12 85 13 [1,9,0,7,0,3,5,0,11,2,4] [12] [] t165646 = true := by
  decide +kernel
def t165645 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t165645_ok : checkTreeNode 12 85 13 [1,9,0,7,0,3,5,11,12,2,4] [] [] t165645 = true := by
  decide +kernel
def t165644 : CertTree := (.conflictDup 3 5 5 8)
theorem t165644_ok : checkTreeNode 12 85 13 [1,9,0,7,12,3,5,11,0,2,4] [] [] t165644 = true := by
  decide +kernel
def t165643 : CertTree := (.conflictDup 2 4 5 8)
theorem t165643_ok : checkTreeNode 12 85 13 [1,9,12,7,0,3,5,11,0,2,4] [] [] t165643 = true := by
  decide +kernel
def t165642 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t165642_ok : checkTreeNode 12 85 13 [1,9,0,7,0,3,5,11,0,2,4] [12] [] t165642 = true := by
  decide +kernel
def t165641 : CertTree := (.conflictDup 3 5 8 11)
theorem t165641_ok : checkTreeNode 12 85 13 [1,9,0,7,11,3,5,0,12,2,4] [] [] t165641 = true := by
  decide +kernel
def t165640 : CertTree := (.dual 14 [(1,p 0x172d2816938b498524a3c618830c2)] [])
theorem t165640_ok : checkTreeNode 12 85 13 [1,9,0,7,11,3,5,12,0,2,4] [] [] t165640 = true := by
  decide +kernel
def t165639 : CertTree := (.conflictDup 2 4 4 7)
theorem t165639_ok : checkTreeNode 12 85 13 [1,9,12,7,11,3,5,0,0,2,4] [] [] t165639 = true := by
  decide +kernel
def t165638 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t165638_ok : checkTreeNode 12 85 13 [1,9,0,7,11,3,5,0,0,2,4] [12] [] t165638 = true := by
  decide +kernel
def t165637 : CertTree := (.conflictDup 2 4 8 11)
theorem t165637_ok : checkTreeNode 12 85 13 [1,9,11,7,0,3,5,0,12,2,4] [] [] t165637 = true := by
  decide +kernel
def t165636 : CertTree := (.conflictDup 1 3 5 8)
theorem t165636_ok : checkTreeNode 12 85 13 [1,9,11,7,0,3,5,12,0,2,4] [] [] t165636 = true := by
  decide +kernel
def t165635 : CertTree := (.conflictDup 1 3 4 7)
theorem t165635_ok : checkTreeNode 12 85 13 [1,9,11,7,12,3,5,0,0,2,4] [] [] t165635 = true := by
  decide +kernel
def t165634 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t165634_ok : checkTreeNode 12 85 13 [1,9,11,7,0,3,5,0,0,2,4] [12] [] t165634 = true := by
  decide +kernel
def t165633 : CertTree := (.conflictDup 2 4 6 8)
theorem t165633_ok : checkTreeNode 12 85 13 [1,0,7,10,0,3,5,12,9,2,4] [] [] t165633 = true := by
  decide +kernel
def t165632 : CertTree := (.conflictDup 4 6 8 11)
theorem t165632_ok : checkTreeNode 12 85 13 [1,0,7,10,12,3,5,0,9,2,4] [] [] t165632 = true := by
  decide +kernel
def t165631 : CertTree := (.advance 0 2 t190760)
theorem t165631_ok : checkTreeNode 12 85 13 [1,12,7,10,0,3,5,0,9,2,4] [] [] t165631 = true := by
  dsimp only [t165631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190760_ok]
  decide +kernel
def t165630 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t165630_ok : checkTreeNode 12 85 13 [1,0,7,10,0,3,5,0,9,2,4] [12] [] t165630 = true := by
  decide +kernel
def t165629 : CertTree := (.conflictDup 0 3 8 11)
theorem t165629_ok : checkTreeNode 12 85 13 [1,10,7,9,0,3,5,0,12,2,4] [] [] t165629 = true := by
  decide +kernel
def t165628 : CertTree := (.conflictDup 1 3 6 8)
theorem t165628_ok : checkTreeNode 12 85 13 [1,10,7,9,0,3,5,12,0,2,4] [] [] t165628 = true := by
  decide +kernel
def t165627 : CertTree := (.dual 10001 [(435,p 0x5d72d071683084144208),(869,p 0x174c841c420c),(435,p 0x2e4210)] [])
theorem t165627_ok : checkTreeNode 12 85 13 [1,10,7,9,12,3,5,0,0,2,4] [] [] t165627 = true := by
  decide +kernel
def t165626 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t165626_ok : checkTreeNode 12 85 13 [1,10,7,9,0,3,5,0,0,2,4] [12] [] t165626 = true := by
  decide +kernel
def t165625 : CertTree := (.conflictDup 1 3 7 9)
theorem t165625_ok : checkTreeNode 12 85 13 [1,10,9,0,5,3,0,7,12,2,4] [] [] t165625 = true := by
  decide +kernel
def t165624 : CertTree := (.conflictDup 1 3 6 8)
theorem t165624_ok : checkTreeNode 12 85 13 [1,10,9,0,5,3,12,7,0,2,4] [] [] t165624 = true := by
  decide +kernel
def t165623 : CertTree := (.conflictDup 0 3 3 6)
theorem t165623_ok : checkTreeNode 12 85 13 [1,10,9,12,5,3,0,7,0,2,4] [] [] t165623 = true := by
  decide +kernel
def t165622 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165622_ok : checkTreeNode 12 85 13 [1,10,9,0,5,3,0,7,0,2,4] [12] [] t165622 = true := by
  decide +kernel
def t165621 : CertTree := (.conflictDup 3 6 7 9)
theorem t165621_ok : checkTreeNode 12 85 13 [1,9,0,11,5,3,0,7,12,2,4] [] [] t165621 = true := by
  decide +kernel
def t165620 : CertTree := (.conflictDup 3 6 6 8)
theorem t165620_ok : checkTreeNode 12 85 13 [1,9,0,11,5,3,12,7,0,2,4] [] [] t165620 = true := by
  decide +kernel
def t165619 : CertTree := (.branch false t190757 [(6,t190758),(8,t190759)])
theorem t165619_ok : checkTreeNode 12 85 13 [1,9,12,11,5,3,0,7,0,2,4] [] [] t165619 = true := by
  dsimp only [t165619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190757_ok,t190758_ok,t190759_ok]
  decide +kernel
def t165618 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t165618_ok : checkTreeNode 12 85 13 [1,9,0,11,5,3,0,7,0,2,4] [12] [] t165618 = true := by
  decide +kernel
def t165617 : CertTree := (.conflictDup 0 3 7 10)
theorem t165617_ok : checkTreeNode 12 85 13 [1,9,11,0,5,3,0,7,12,2,4] [] [] t165617 = true := by
  decide +kernel
def t165616 : CertTree := (.conflictDup 1 3 4 7)
theorem t165616_ok : checkTreeNode 12 85 13 [1,9,11,0,5,3,12,7,0,2,4] [] [] t165616 = true := by
  decide +kernel
def t165615 : CertTree := (.conflictDup 1 3 3 6)
theorem t165615_ok : checkTreeNode 12 85 13 [1,9,11,12,5,3,0,7,0,2,4] [] [] t165615 = true := by
  decide +kernel
def t165614 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165614_ok : checkTreeNode 12 85 13 [1,9,11,0,5,3,0,7,0,2,4] [12] [] t165614 = true := by
  decide +kernel
def t165613 : CertTree := (.conflictDup 0 3 8 11)
theorem t165613_ok : checkTreeNode 12 85 13 [1,10,7,0,5,3,0,9,12,2,4] [] [] t165613 = true := by
  decide +kernel
def t165612 : CertTree := (.branch false t190754 [(3,t190755),(8,t190756)])
theorem t165612_ok : checkTreeNode 12 85 13 [1,10,7,0,5,3,12,9,0,2,4] [] [] t165612 = true := by
  dsimp only [t165612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190754_ok,t190755_ok,t190756_ok]
  decide +kernel
def t165611 : CertTree := (.conflictDup 1 3 3 5)
theorem t165611_ok : checkTreeNode 12 85 13 [1,10,7,12,5,3,0,9,0,2,4] [] [] t165611 = true := by
  decide +kernel
def t165610 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165610_ok : checkTreeNode 12 85 13 [1,10,7,0,5,3,0,9,0,2,4] [12] [] t165610 = true := by
  decide +kernel
def t165609 : CertTree := (.branch false t190751 [(3,t190752),(6,t190753)])
theorem t165609_ok : checkTreeNode 12 85 13 [1,9,7,0,5,3,0,11,12,2,4] [] [] t165609 = true := by
  dsimp only [t165609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190751_ok,t190752_ok,t190753_ok]
  decide +kernel
def t165608 : CertTree := (.branch false t190748 [(3,t190749),(8,t190750)])
theorem t165608_ok : checkTreeNode 12 85 13 [1,9,7,0,5,3,12,11,0,2,4] [] [] t165608 = true := by
  dsimp only [t165608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190748_ok,t190749_ok,t190750_ok]
  decide +kernel
def t165607 : CertTree := (.conflictDup 0 3 3 5)
theorem t165607_ok : checkTreeNode 12 85 13 [1,9,7,12,5,3,0,11,0,2,4] [] [] t165607 = true := by
  decide +kernel
def t165606 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165606_ok : checkTreeNode 12 85 13 [1,9,7,0,5,3,0,11,0,2,4] [12] [] t165606 = true := by
  decide +kernel
def t165605 : CertTree := (.conflictDup 5 7 8 10)
theorem t165605_ok : checkTreeNode 12 85 13 [1,9,7,0,5,3,11,0,12,2,4] [] [] t165605 = true := by
  decide +kernel
def t165604 : CertTree := (.branch false t190745 [(3,t190746),(8,t190747)])
theorem t165604_ok : checkTreeNode 12 85 13 [1,9,7,0,5,3,11,12,0,2,4] [] [] t165604 = true := by
  dsimp only [t165604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190745_ok,t190746_ok,t190747_ok]
  decide +kernel
def t165603 : CertTree := (.conflictDup 2 4 4 7)
theorem t165603_ok : checkTreeNode 12 85 13 [1,9,7,12,5,3,11,0,0,2,4] [] [] t165603 = true := by
  decide +kernel
def t165602 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t165602_ok : checkTreeNode 12 85 13 [1,9,7,0,5,3,11,0,0,2,4] [12] [] t165602 = true := by
  decide +kernel
def t129174 : CertTree := (.branch false t165650 [(4,t165651),(7,t165652),(8,t165653)])
theorem t129174_ok : checkTreeNode 12 85 12 [1,10,9,7,0,3,5,0,0,2,4] [] [] t129174 = true := by
  dsimp only [t129174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165650_ok,t165651_ok,t165652_ok,t165653_ok]
  decide +kernel
def t129173 : CertTree := (.branch false t165646 [(2,t165647),(4,t165648),(7,t165649)])
theorem t129173_ok : checkTreeNode 12 85 12 [1,9,0,7,0,3,5,0,11,2,4] [] [] t129173 = true := by
  dsimp only [t129173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165646_ok,t165647_ok,t165648_ok,t165649_ok]
  decide +kernel
def t129172 : CertTree := (.branch false t165642 [(2,t165643),(4,t165644),(8,t165645)])
theorem t129172_ok : checkTreeNode 12 85 12 [1,9,0,7,0,3,5,11,0,2,4] [] [] t129172 = true := by
  dsimp only [t129172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165642_ok,t165643_ok,t165644_ok,t165645_ok]
  decide +kernel
def t129171 : CertTree := (.branch false t165638 [(2,t165639),(7,t165640),(8,t165641)])
theorem t129171_ok : checkTreeNode 12 85 12 [1,9,0,7,11,3,5,0,0,2,4] [] [] t129171 = true := by
  dsimp only [t129171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165638_ok,t165639_ok,t165640_ok,t165641_ok]
  decide +kernel
def t129170 : CertTree := (.branch false t165634 [(4,t165635),(7,t165636),(8,t165637)])
theorem t129170_ok : checkTreeNode 12 85 12 [1,9,11,7,0,3,5,0,0,2,4] [] [] t129170 = true := by
  dsimp only [t129170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165634_ok,t165635_ok,t165636_ok,t165637_ok]
  decide +kernel
def t129169 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t129169_ok : checkTreeNode 12 85 12 [1,9,0,7,0,3,5,0,0,2,4] [11] [] t129169 = true := by
  decide +kernel
def t129168 : CertTree := (.branch false t165630 [(1,t165631),(4,t165632),(7,t165633)])
theorem t129168_ok : checkTreeNode 12 85 12 [1,0,7,10,0,3,5,0,9,2,4] [] [] t129168 = true := by
  dsimp only [t129168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165630_ok,t165631_ok,t165632_ok,t165633_ok]
  decide +kernel
def t129167 : CertTree := (.branch false t165626 [(4,t165627),(7,t165628),(8,t165629)])
theorem t129167_ok : checkTreeNode 12 85 12 [1,10,7,9,0,3,5,0,0,2,4] [] [] t129167 = true := by
  dsimp only [t129167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165626_ok,t165627_ok,t165628_ok,t165629_ok]
  decide +kernel
def t129166 : CertTree := (.branch false t165622 [(3,t165623),(6,t165624),(8,t165625)])
theorem t129166_ok : checkTreeNode 12 85 12 [1,10,9,0,5,3,0,7,0,2,4] [] [] t129166 = true := by
  dsimp only [t129166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165622_ok,t165623_ok,t165624_ok,t165625_ok]
  decide +kernel
def t129165 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24318818c2)] [])
theorem t129165_ok : checkTreeNode 12 85 12 [1,9,0,0,5,3,0,7,11,2,4] [] [] t129165 = true := by
  decide +kernel
def t129164 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692913c618830c2)] [])
theorem t129164_ok : checkTreeNode 12 85 12 [1,9,0,0,5,3,11,7,0,2,4] [] [] t129164 = true := by
  decide +kernel
def t129163 : CertTree := (.branch false t165618 [(2,t165619),(6,t165620),(8,t165621)])
theorem t129163_ok : checkTreeNode 12 85 12 [1,9,0,11,5,3,0,7,0,2,4] [] [] t129163 = true := by
  dsimp only [t129163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165618_ok,t165619_ok,t165620_ok,t165621_ok]
  decide +kernel
def t129162 : CertTree := (.branch false t165614 [(3,t165615),(6,t165616),(8,t165617)])
theorem t129162_ok : checkTreeNode 12 85 12 [1,9,11,0,5,3,0,7,0,2,4] [] [] t129162 = true := by
  dsimp only [t129162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165614_ok,t165615_ok,t165616_ok,t165617_ok]
  decide +kernel
def t129161 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t129161_ok : checkTreeNode 12 85 12 [1,9,0,0,5,3,0,7,0,2,4] [11] [] t129161 = true := by
  decide +kernel
def t129160 : CertTree := (.branch false t165610 [(3,t165611),(6,t165612),(8,t165613)])
theorem t129160_ok : checkTreeNode 12 85 12 [1,10,7,0,5,3,0,9,0,2,4] [] [] t129160 = true := by
  dsimp only [t129160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165610_ok,t165611_ok,t165612_ok,t165613_ok]
  decide +kernel
def t129159 : CertTree := (.conflictDup 0 3 8 11)
theorem t129159_ok : checkTreeNode 12 85 12 [1,9,7,0,5,3,0,0,11,2,4] [] [] t129159 = true := by
  decide +kernel
def t129158 : CertTree := (.branch false t165606 [(3,t165607),(6,t165608),(8,t165609)])
theorem t129158_ok : checkTreeNode 12 85 12 [1,9,7,0,5,3,0,11,0,2,4] [] [] t129158 = true := by
  dsimp only [t129158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165606_ok,t165607_ok,t165608_ok,t165609_ok]
  decide +kernel
def t129157 : CertTree := (.branch false t165602 [(3,t165603),(7,t165604),(8,t165605)])
theorem t129157_ok : checkTreeNode 12 85 12 [1,9,7,0,5,3,11,0,0,2,4] [] [] t129157 = true := by
  dsimp only [t129157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165602_ok,t165603_ok,t165604_ok,t165605_ok]
  decide +kernel
def t129156 : CertTree := (.conflictDup 1 3 3 5)
theorem t129156_ok : checkTreeNode 12 85 12 [1,9,7,11,5,3,0,0,0,2,4] [] [] t129156 = true := by
  decide +kernel
def t129155 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t129155_ok : checkTreeNode 12 85 12 [1,9,7,0,5,3,0,0,0,2,4] [11] [] t129155 = true := by
  decide +kernel
def t91691 : CertTree := (.conflictDup 2 4 8 11)
theorem t91691_ok : checkTreeNode 12 85 11 [1,0,9,7,0,3,5,0,10,2,4] [] [] t91691 = true := by
  decide +kernel
def t91690 : CertTree := (.dual 84 [(1,p 0x5cb4a05a4e2d2622414820a31e3882),(6,p 0x5cb4a05a4e2d262241481ca3122082)] [])
theorem t91690_ok : checkTreeNode 12 85 11 [1,0,9,7,0,3,5,10,0,2,4] [] [] t91690 = true := by
  decide +kernel
def t91689 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t91689_ok : checkTreeNode 12 85 11 [1,0,9,7,10,3,5,0,0,2,4] [] [] t91689 = true := by
  decide +kernel
def t91688 : CertTree := (.advance 0 2 t129174)
theorem t91688_ok : checkTreeNode 12 85 11 [1,10,9,7,0,3,5,0,0,2,4] [] [] t91688 = true := by
  dsimp only [t91688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129174_ok]
  decide +kernel
def t91687 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t91687_ok : checkTreeNode 12 85 11 [1,0,9,7,0,3,5,0,0,2,4] [10] [] t91687 = true := by
  decide +kernel
def t91686 : CertTree := (.branch false t129169 [(2,t129170),(4,t129171),(7,t129172),(8,t129173)])
theorem t91686_ok : checkTreeNode 12 85 11 [1,9,0,7,0,3,5,0,0,2,4] [] [] t91686 = true := by
  dsimp only [t91686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129169_ok,t129170_ok,t129171_ok,t129172_ok,t129173_ok]
  decide +kernel
def t91685 : CertTree := (.conflictDup 6 8 8 11)
theorem t91685_ok : checkTreeNode 12 85 11 [1,0,7,0,0,3,5,10,9,2,4] [] [] t91685 = true := by
  decide +kernel
def t91684 : CertTree := (.dual 10006 [(556,p 0x2e5a0e2d0612828f1c831a3082),(1111,p 0x890838910830e1882)] [])
theorem t91684_ok : checkTreeNode 12 85 11 [1,0,7,0,10,3,5,0,9,2,4] [] [] t91684 = true := by
  decide +kernel
def t91683 : CertTree := (.advance 8 10 t129168)
theorem t91683_ok : checkTreeNode 12 85 11 [1,0,7,10,0,3,5,0,9,2,4] [] [] t91683 = true := by
  dsimp only [t91683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129168_ok]
  decide +kernel
def t91682 : CertTree := (.conflictDup 0 2 8 10)
theorem t91682_ok : checkTreeNode 12 85 11 [1,10,7,0,0,3,5,0,9,2,4] [] [] t91682 = true := by
  decide +kernel
def t91681 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t91681_ok : checkTreeNode 12 85 11 [1,0,7,0,0,3,5,0,9,2,4] [10] [] t91681 = true := by
  decide +kernel
def t91680 : CertTree := (.conflictDup 2 4 8 11)
theorem t91680_ok : checkTreeNode 12 85 11 [1,0,7,9,0,3,5,0,10,2,4] [] [] t91680 = true := by
  decide +kernel
def t91679 : CertTree := (.dual 84 [(1,p 0x5cb4a05a4e2d2622414820a31e3882),(6,p 0x5cb4a05a4e2d262241481ca3122082)] [])
theorem t91679_ok : checkTreeNode 12 85 11 [1,0,7,9,0,3,5,10,0,2,4] [] [] t91679 = true := by
  decide +kernel
def t91678 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t91678_ok : checkTreeNode 12 85 11 [1,0,7,9,10,3,5,0,0,2,4] [] [] t91678 = true := by
  decide +kernel
def t91677 : CertTree := (.advance 0 2 t129167)
theorem t91677_ok : checkTreeNode 12 85 11 [1,10,7,9,0,3,5,0,0,2,4] [] [] t91677 = true := by
  dsimp only [t91677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129167_ok]
  decide +kernel
def t91676 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t91676_ok : checkTreeNode 12 85 11 [1,0,7,9,0,3,5,0,0,2,4] [10] [] t91676 = true := by
  decide +kernel
def t91675 : CertTree := (.dual 9998 [(333,p 0x172ce61672911c831a3082),(1000,p 0x111ce60e728d14830e1882),(1334,p 0xa1082)] [])
theorem t91675_ok : checkTreeNode 12 85 11 [1,0,9,0,5,3,0,7,10,2,4] [] [] t91675 = true := by
  decide +kernel
def t91674 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692911c831a3082)] [])
theorem t91674_ok : checkTreeNode 12 85 11 [1,0,9,0,5,3,10,7,0,2,4] [] [] t91674 = true := by
  decide +kernel
def t91673 : CertTree := (.dual 9999 [(306,p 0x5cb4a0b96730839441c81ce31a3082),(102,p 0x2e5a504c839839ca1ce4162082),(816,p 0x172d282241cc1ce5122082),(103,p 0x16948f1ce60a1082),(408,p 0x4a521ce70a1082),(153,p 0xa1082)] [])
theorem t91673_ok : checkTreeNode 12 85 11 [1,0,9,10,5,3,0,7,0,2,4] [] [] t91673 = true := by
  decide +kernel
def t91672 : CertTree := (.advance 0 2 t129166)
theorem t91672_ok : checkTreeNode 12 85 11 [1,10,9,0,5,3,0,7,0,2,4] [] [] t91672 = true := by
  dsimp only [t91672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129166_ok]
  decide +kernel
def t91671 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t91671_ok : checkTreeNode 12 85 11 [1,0,9,0,5,3,0,7,0,2,4] [10] [] t91671 = true := by
  decide +kernel
def t91670 : CertTree := (.branch false t129161 [(2,t129162),(3,t129163),(6,t129164),(8,t129165)])
theorem t91670_ok : checkTreeNode 12 85 11 [1,9,0,0,5,3,0,7,0,2,4] [] [] t91670 = true := by
  dsimp only [t91670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129161_ok,t129162_ok,t129163_ok,t129164_ok,t129165_ok]
  decide +kernel
def t91669 : CertTree := (.dual 10 [(2,p 0x1120e60e728d14830e1882),(1,p 0xa1082)] [])
theorem t91669_ok : checkTreeNode 12 85 11 [1,0,7,0,5,3,0,9,10,2,4] [] [] t91669 = true := by
  decide +kernel
def t91668 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692911c831a3082)] [])
theorem t91668_ok : checkTreeNode 12 85 11 [1,0,7,0,5,3,10,9,0,2,4] [] [] t91668 = true := by
  decide +kernel
def t91667 : CertTree := (.dual 9999 [(306,p 0x5cb4a0b96730839441c81ce31a3082),(102,p 0x2e5a504c839839ca1ce4162082),(816,p 0x172d282241cc1ce5122082),(103,p 0x16948f1ce60a1082),(408,p 0x4a521ce70a1082),(153,p 0xa1082)] [])
theorem t91667_ok : checkTreeNode 12 85 11 [1,0,7,10,5,3,0,9,0,2,4] [] [] t91667 = true := by
  decide +kernel
def t91666 : CertTree := (.advance 0 2 t129160)
theorem t91666_ok : checkTreeNode 12 85 11 [1,10,7,0,5,3,0,9,0,2,4] [] [] t91666 = true := by
  dsimp only [t91666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129160_ok]
  decide +kernel
def t91665 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t91665_ok : checkTreeNode 12 85 11 [1,0,7,0,5,3,0,9,0,2,4] [10] [] t91665 = true := by
  decide +kernel
def t91664 : CertTree := (.branch false t129155 [(3,t129156),(6,t129157),(7,t129158),(8,t129159)])
theorem t91664_ok : checkTreeNode 12 85 11 [1,9,7,0,5,3,0,0,0,2,4] [] [] t91664 = true := by
  dsimp only [t91664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129155_ok,t129156_ok,t129157_ok,t129158_ok,t129159_ok]
  decide +kernel
def t55274 : CertTree := (.dual 10000 [(769,p 0x5cb41c5a0c4472907922082),(1154,p 0x629438a1082),(1539,p 0x38a1082)] [])
theorem t55274_ok : checkTreeNode 12 85 10 [1,0,0,7,0,3,5,0,9,2,4] [] [] t55274 = true := by
  decide +kernel
def t55273 : CertTree := (.dual 9997 [(476,p 0xb96940b49c5a4c44829079a3082),(357,p 0xb96940b49c5a4c4472905922082),(1310,p 0x38a1082)] [])
theorem t55273_ok : checkTreeNode 12 85 10 [1,0,0,7,0,3,5,9,0,2,4] [] [] t55273 = true := by
  decide +kernel
def t55272 : CertTree := (.dual 10006 [(556,p 0xbae5a0e2d0610828841079e3882),(1111,p 0x1744841c38a1082),(555,p 0x38a1082)] [])
theorem t55272_ok : checkTreeNode 12 85 10 [1,0,0,7,9,3,5,0,0,2,4] [] [] t55272 = true := by
  decide +kernel
def t55271 : CertTree := (.branch false t91687 [(1,t91688),(4,t91689),(7,t91690),(8,t91691)])
theorem t55271_ok : checkTreeNode 12 85 10 [1,0,9,7,0,3,5,0,0,2,4] [] [] t55271 = true := by
  dsimp only [t55271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91687_ok,t91688_ok,t91689_ok,t91690_ok,t91691_ok]
  decide +kernel
def t55270 : CertTree := (.advance 0 2 t91686)
theorem t55270_ok : checkTreeNode 12 85 10 [1,9,0,7,0,3,5,0,0,2,4] [] [] t55270 = true := by
  dsimp only [t55270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91686_ok]
  decide +kernel
def t55269 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t55269_ok : checkTreeNode 12 85 10 [1,0,0,7,0,3,5,0,0,2,4] [9] [] t55269 = true := by
  decide +kernel
def t55268 : CertTree := (.branch false t91681 [(1,t91682),(3,t91683),(4,t91684),(7,t91685)])
theorem t55268_ok : checkTreeNode 12 85 10 [1,0,7,0,0,3,5,0,9,2,4] [] [] t55268 = true := by
  dsimp only [t55268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91681_ok,t91682_ok,t91683_ok,t91684_ok,t91685_ok]
  decide +kernel
def t55267 : CertTree := (.dual 50 [(2,p 0xb96940b49c5a4c4511c83162882),(1,p 0xb96940b49c5a4c44f1c83122082),(7,p 0x525234910830e1882)] [])
theorem t55267_ok : checkTreeNode 12 85 10 [1,0,7,0,0,3,5,9,0,2,4] [] [] t55267 = true := by
  decide +kernel
def t55266 : CertTree := (.dual 10000 [(408,p 0xbae5a0e2d061482911c831a3082),(510,p 0x5d1210710830d10830e1882),(919,p 0xba2420e14840e1882),(102,p 0x21080a1082)] [])
theorem t55266_ok : checkTreeNode 12 85 10 [1,0,7,0,9,3,5,0,0,2,4] [] [] t55266 = true := by
  decide +kernel
def t55265 : CertTree := (.branch false t91676 [(1,t91677),(4,t91678),(7,t91679),(8,t91680)])
theorem t55265_ok : checkTreeNode 12 85 10 [1,0,7,9,0,3,5,0,0,2,4] [] [] t55265 = true := by
  dsimp only [t55265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91676_ok,t91677_ok,t91678_ok,t91679_ok,t91680_ok]
  decide +kernel
def t55264 : CertTree := (.dual 10000 [(3333,p 0x2e89083884187922106),(3334,p 0x2108)] [])
theorem t55264_ok : checkTreeNode 12 85 10 [1,9,7,0,0,3,5,0,0,2,4] [] [] t55264 = true := by
  decide +kernel
def t55263 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t55263_ok : checkTreeNode 12 85 10 [1,0,7,0,0,3,5,0,0,2,4] [9] [] t55263 = true := by
  decide +kernel
def t55262 : CertTree := (.dual 10001 [(1667,p 0x2241cc1ce51a48e1882),(833,p 0xf1ce61a38a1082),(833,p 0x10840a1082)] [])
theorem t55262_ok : checkTreeNode 12 85 10 [1,0,0,0,5,3,0,7,9,2,4] [] [] t55262 = true := by
  decide +kernel
def t55261 : CertTree := (.dual 20 [(1,p 0xb96940b49c5a4c2d252289a3082),(1,p 0x1729281a48e1882),(2,p 0x38a1082)] [])
theorem t55261_ok : checkTreeNode 12 85 10 [1,0,0,0,5,3,9,7,0,2,4] [] [] t55261 = true := by
  decide +kernel
def t55260 : CertTree := (.dual 80 [(1,p 0xb9694172ce614728839079a3082),(4,p 0xb96941120e61072873906922082),(7,p 0x5cb4a0890730739458e1882)] [])
theorem t55260_ok : checkTreeNode 12 85 10 [1,0,0,9,5,3,0,7,0,2,4] [] [] t55260 = true := by
  decide +kernel
def t55259 : CertTree := (.branch false t91671 [(1,t91672),(3,t91673),(6,t91674),(8,t91675)])
theorem t55259_ok : checkTreeNode 12 85 10 [1,0,9,0,5,3,0,7,0,2,4] [] [] t55259 = true := by
  dsimp only [t55259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91671_ok,t91672_ok,t91673_ok,t91674_ok,t91675_ok]
  decide +kernel
def t55258 : CertTree := (.advance 0 2 t91670)
theorem t55258_ok : checkTreeNode 12 85 10 [1,9,0,0,5,3,0,7,0,2,4] [] [] t55258 = true := by
  dsimp only [t55258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91670_ok]
  decide +kernel
def t55257 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t55257_ok : checkTreeNode 12 85 10 [1,0,0,0,5,3,0,7,0,2,4] [9] [] t55257 = true := by
  decide +kernel
def t55256 : CertTree := (.dual 10 [(1,p 0x5d120e60e728d14830e1882),(1,p 0x54f1ce60e728d10830e1882),(1,p 0x89e39cc10840a1082)] [])
theorem t55256_ok : checkTreeNode 12 85 10 [1,0,7,0,5,3,0,0,9,2,4] [] [] t55256 = true := by
  decide +kernel
def t55255 : CertTree := (.branch false t91665 [(1,t91666),(3,t91667),(6,t91668),(8,t91669)])
theorem t55255_ok : checkTreeNode 12 85 10 [1,0,7,0,5,3,0,9,0,2,4] [] [] t55255 = true := by
  dsimp only [t55255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91665_ok,t91666_ok,t91667_ok,t91668_ok,t91669_ok]
  decide +kernel
def t55254 : CertTree := (.dual 10000 [(408,p 0xbae5a0e2d061482911c831a3082),(510,p 0x5d1210710830d10830e1882),(919,p 0xba2420e14840e1882),(102,p 0x21080a1082)] [])
theorem t55254_ok : checkTreeNode 12 85 10 [1,0,7,0,5,3,9,0,0,2,4] [] [] t55254 = true := by
  decide +kernel
def t55253 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t55253_ok : checkTreeNode 12 85 10 [1,0,7,9,5,3,0,0,0,2,4] [] [] t55253 = true := by
  decide +kernel
def t55252 : CertTree := (.advance 0 2 t91664)
theorem t55252_ok : checkTreeNode 12 85 10 [1,9,7,0,5,3,0,0,0,2,4] [] [] t55252 = true := by
  dsimp only [t55252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91664_ok]
  decide +kernel
def t55251 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t55251_ok : checkTreeNode 12 85 10 [1,0,7,0,5,3,0,0,0,2,4] [9] [] t55251 = true := by
  decide +kernel
def t29551 : CertTree := (.branch false t55269 [(1,t55270),(2,t55271),(4,t55272),(7,t55273),(8,t55274)])
theorem t29551_ok : checkTreeNode 12 85 9 [1,0,0,7,0,3,5,0,0,2,4] [] [] t29551 = true := by
  dsimp only [t29551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55269_ok,t55270_ok,t55271_ok,t55272_ok,t55273_ok,t55274_ok]
  decide +kernel
def t29550 : CertTree := (.branch false t55263 [(1,t55264),(3,t55265),(4,t55266),(7,t55267),(8,t55268)])
theorem t29550_ok : checkTreeNode 12 85 9 [1,0,7,0,0,3,5,0,0,2,4] [] [] t29550 = true := by
  dsimp only [t29550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55263_ok,t55264_ok,t55265_ok,t55266_ok,t55267_ok,t55268_ok]
  decide +kernel
def t29549 : CertTree := (.branch false t55257 [(1,t55258),(2,t55259),(3,t55260),(6,t55261),(8,t55262)])
theorem t29549_ok : checkTreeNode 12 85 9 [1,0,0,0,5,3,0,7,0,2,4] [] [] t29549 = true := by
  dsimp only [t29549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55257_ok,t55258_ok,t55259_ok,t55260_ok,t55261_ok,t55262_ok]
  decide +kernel
def t29548 : CertTree := (.branch false t55251 [(1,t55252),(3,t55253),(6,t55254),(7,t55255),(8,t55256)])
theorem t29548_ok : checkTreeNode 12 85 9 [1,0,7,0,5,3,0,0,0,2,4] [] [] t29548 = true := by
  dsimp only [t29548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55251_ok,t55252_ok,t55253_ok,t55254_ok,t55255_ok,t55256_ok]
  decide +kernel
def t15042 : CertTree := (.dual 10000 [(165,p 0xb96838b41889e7922082),(549,p 0xb96838a41879e7922082),(165,p 0xb96838a41879248e1882),(2528,p 0x59238a1082)] [])
theorem t15042_ok : checkTreeNode 12 85 8 [1,0,0,0,0,3,5,0,7,2,4] [] [] t15042 = true := by
  decide +kernel
def t15041 : CertTree := (.dual 9998 [(833,p 0x172d2816938b49889e6922082),(1250,p 0x69238a1082),(1250,p 0x1238a1082)] [])
theorem t15041_ok : checkTreeNode 12 85 8 [1,0,0,0,0,3,5,7,0,2,4] [] [] t15041 = true := by
  decide +kernel
def t15040 : CertTree := (.dual 10000 [(51,p 0x175cb41c5a0c2d052a89e3882),(306,p 0x175cb41c5a0c2d052289e3882),(51,p 0x175cb41c5a0c2d052279a3082),(51,p 0x5d121071a38e1882),(1157,p 0x5d121071638e1882),(51,p 0x2e421014840a1082),(136,p 0x421010840a1082)] [])
theorem t15040_ok : checkTreeNode 12 85 8 [1,0,0,0,7,3,5,0,0,2,4] [] [] t15040 = true := by
  decide +kernel
def t15039 : CertTree := (.advance 5 7 t29551)
theorem t15039_ok : checkTreeNode 12 85 8 [1,0,0,7,0,3,5,0,0,2,4] [] [] t15039 = true := by
  dsimp only [t15039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29551_ok]
  decide +kernel
def t15038 : CertTree := (.advance 5 7 t29550)
theorem t15038_ok : checkTreeNode 12 85 8 [1,0,7,0,0,3,5,0,0,2,4] [] [] t15038 = true := by
  dsimp only [t15038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29550_ok]
  decide +kernel
def t15037 : CertTree := (.conflictDup 0 2 5 7)
theorem t15037_ok : checkTreeNode 12 85 8 [1,7,0,0,0,3,5,0,0,2,4] [] [] t15037 = true := by
  decide +kernel
def t15036 : CertTree := (.dual 48 [(2,p 0x2eb96838941889e6962882),(1,p 0x2eb92838841879a5922082),(2,p 0x2eb90838841879a4922082),(3,p 0x1744841c69638e1882),(1,p 0x10840b10840a1082)] [])
theorem t15036_ok : checkTreeNode 12 85 8 [1,0,0,0,0,3,5,0,0,2,4] [7] [] t15036 = true := by
  decide +kernel
def t15035 : CertTree := (.dual 10001 [(303,p 0xbae59cc2ce51e79a3082),(606,p 0xba239cc1ce51a58e1882),(152,p 0x89e39cc1ce51a58e1882),(1969,p 0x111ce71238a1082)] [])
theorem t15035_ok : checkTreeNode 12 85 8 [1,0,0,0,5,3,0,0,7,2,4] [] [] t15035 = true := by
  decide +kernel
def t15034 : CertTree := (.advance 4 6 t29549)
theorem t15034_ok : checkTreeNode 12 85 8 [1,0,0,0,5,3,0,7,0,2,4] [] [] t15034 = true := by
  dsimp only [t15034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29549_ok]
  decide +kernel
def t15033 : CertTree := (.dual 10000 [(51,p 0x175cb41c5a0c2d052a89e3882),(306,p 0x175cb41c5a0c2d052289e3882),(51,p 0x175cb41c5a0c2d052279a3082),(51,p 0x5d121071a38e1882),(1157,p 0x5d121071638e1882),(51,p 0x2e421014840a1082),(136,p 0x421010840a1082)] [])
theorem t15033_ok : checkTreeNode 12 85 8 [1,0,0,0,5,3,7,0,0,2,4] [] [] t15033 = true := by
  decide +kernel
def t15032 : CertTree := (.dual 10003 [(488,p 0x175d728e610728839069a3082),(366,p 0x175d120e60e72873906922082),(1219,p 0x1544739c38a1082),(244,p 0x111ce70a1082)] [])
theorem t15032_ok : checkTreeNode 12 85 8 [1,0,0,7,5,3,0,0,0,2,4] [] [] t15032 = true := by
  decide +kernel
def t15031 : CertTree := (.advance 4 6 t29548)
theorem t15031_ok : checkTreeNode 12 85 8 [1,0,7,0,5,3,0,0,0,2,4] [] [] t15031 = true := by
  dsimp only [t15031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29548_ok]
  decide +kernel
def t15030 : CertTree := (.conflictDup 0 2 4 6)
theorem t15030_ok : checkTreeNode 12 85 8 [1,7,0,0,5,3,0,0,0,2,4] [] [] t15030 = true := by
  decide +kernel
def t15029 : CertTree := (.dual 48 [(2,p 0x2ebae49cc20e51e6962882),(1,p 0x2eba641cc1ce51a5922082),(2,p 0x2eba241cc1ce51a4922082),(3,p 0x174511ce61638e1882),(1,p 0x2239ce10840a1082)] [])
theorem t15029_ok : checkTreeNode 12 85 8 [1,0,0,0,5,3,0,0,0,2,4] [7] [] t15029 = true := by
  decide +kernel
def t7056 : CertTree := (.branch false t15036 [(1,t15037),(2,t15038),(3,t15039),(4,t15040),(7,t15041),(8,t15042)])
theorem t7056_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,5,0,0,2,4] [] [] t7056 = true := by
  dsimp only [t7056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15036_ok,t15037_ok,t15038_ok,t15039_ok,t15040_ok,t15041_ok,t15042_ok]
  decide +kernel
def t7055 : CertTree := (.branch false t15029 [(1,t15030),(2,t15031),(3,t15032),(6,t15033),(7,t15034),(8,t15035)])
theorem t7055_ok : checkTreeNode 12 85 7 [1,0,0,0,5,3,0,0,0,2,4] [] [] t7055 = true := by
  dsimp only [t7055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15029_ok,t15030_ok,t15031_ok,t15032_ok,t15033_ok,t15034_ok,t15035_ok]
  decide +kernel
def t2740 : CertTree := (.advance 9 11 t7056)
theorem t2740_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,5,0,0,2,4] [] [] t2740 = true := by
  dsimp only [t2740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7056_ok]
  decide +kernel
def t2739 : CertTree := (.advance 9 11 t7055)
theorem t2739_ok : checkTreeNode 12 85 6 [1,0,0,0,5,3,0,0,0,2,4] [] [] t2739 = true := by
  dsimp only [t2739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7055_ok]
  decide +kernel
end Pure12L85
