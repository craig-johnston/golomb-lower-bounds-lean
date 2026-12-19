import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208483 : CertTree := (.conflictDup 3 7 7 10)
theorem t208483_ok : checkTreeNode 12 85 16 [1,4,13,11,12,2,6,15,9,7,3] [] [] t208483 = true := by
  decide +kernel
def t208482 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t208482_ok : checkTreeNode 12 85 16 [1,4,13,11,12,2,6,0,9,7,3] [15] [] t208482 = true := by
  decide +kernel
def t202404 : CertTree := (.branch false t208482 [(7,t208483)])
theorem t202404_ok : checkTreeNode 12 85 15 [1,4,13,11,12,2,6,0,9,7,3] [] [] t202404 = true := by
  dsimp only [t202404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208482_ok,t208483_ok]
  decide +kernel
def t188665 : CertTree := (.conflictDup 4 7 7 9)
theorem t188665_ok : checkTreeNode 12 85 14 [1,4,0,11,13,2,6,12,9,7,3] [] [] t188665 = true := by
  decide +kernel
def t188664 : CertTree := (.conflictDup 1 4 7 10)
theorem t188664_ok : checkTreeNode 12 85 14 [1,4,13,11,0,2,6,12,9,7,3] [] [] t188664 = true := by
  decide +kernel
def t188663 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188663_ok : checkTreeNode 12 85 14 [1,4,0,11,0,2,6,12,9,7,3] [13] [] t188663 = true := by
  decide +kernel
def t188662 : CertTree := (.conflictDup 6 8 8 11)
theorem t188662_ok : checkTreeNode 12 85 14 [1,4,0,11,12,2,6,13,9,7,3] [] [] t188662 = true := by
  decide +kernel
def t188661 : CertTree := (.advance 4 6 t202404)
theorem t188661_ok : checkTreeNode 12 85 14 [1,4,13,11,12,2,6,0,9,7,3] [] [] t188661 = true := by
  dsimp only [t188661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202404_ok]
  decide +kernel
def t188660 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t188660_ok : checkTreeNode 12 85 14 [1,4,0,11,12,2,6,0,9,7,3] [13] [] t188660 = true := by
  decide +kernel
def t188659 : CertTree := (.conflictDup 4 7 7 9)
theorem t188659_ok : checkTreeNode 12 85 14 [1,4,0,11,13,2,6,9,12,7,3] [] [] t188659 = true := by
  decide +kernel
def t188658 : CertTree := (.conflictDup 1 4 7 10)
theorem t188658_ok : checkTreeNode 12 85 14 [1,4,13,11,0,2,6,9,12,7,3] [] [] t188658 = true := by
  decide +kernel
def t188657 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188657_ok : checkTreeNode 12 85 14 [1,4,0,11,0,2,6,9,12,7,3] [13] [] t188657 = true := by
  decide +kernel
def t188656 : CertTree := (.conflictDup 3 5 8 11)
theorem t188656_ok : checkTreeNode 12 85 14 [1,4,0,11,12,2,6,9,13,7,3] [] [] t188656 = true := by
  decide +kernel
def t188655 : CertTree := (.conflictDup 1 3 5 8)
theorem t188655_ok : checkTreeNode 12 85 14 [1,4,13,11,12,2,6,9,0,7,3] [] [] t188655 = true := by
  decide +kernel
def t188654 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188654_ok : checkTreeNode 12 85 14 [1,4,0,11,12,2,6,9,0,7,3] [13] [] t188654 = true := by
  decide +kernel
def t188653 : CertTree := (.conflictDup 3 6 8 11)
theorem t188653_ok : checkTreeNode 12 85 14 [1,4,0,9,12,2,6,11,13,7,3] [] [] t188653 = true := by
  decide +kernel
def t188652 : CertTree := (.conflictDup 1 3 6 8)
theorem t188652_ok : checkTreeNode 12 85 14 [1,4,13,9,12,2,6,11,0,7,3] [] [] t188652 = true := by
  decide +kernel
def t188651 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188651_ok : checkTreeNode 12 85 14 [1,4,0,9,12,2,6,11,0,7,3] [13] [] t188651 = true := by
  decide +kernel
def t188650 : CertTree := (.conflictDup 6 8 8 10)
theorem t188650_ok : checkTreeNode 12 85 14 [1,4,11,9,0,2,6,13,12,7,3] [] [] t188650 = true := by
  decide +kernel
def t188649 : CertTree := (.conflictDup 3 5 8 11)
theorem t188649_ok : checkTreeNode 12 85 14 [1,4,11,9,13,2,6,0,12,7,3] [] [] t188649 = true := by
  decide +kernel
def t188648 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t188648_ok : checkTreeNode 12 85 14 [1,4,11,9,0,2,6,0,12,7,3] [13] [] t188648 = true := by
  decide +kernel
def t188647 : CertTree := (.conflictDup 6 8 8 11)
theorem t188647_ok : checkTreeNode 12 85 14 [1,4,10,11,0,2,6,13,7,9,3] [] [] t188647 = true := by
  decide +kernel
def t188646 : CertTree := (.conflictDup 2 4 4 7)
theorem t188646_ok : checkTreeNode 12 85 14 [1,4,10,11,13,2,6,0,7,9,3] [] [] t188646 = true := by
  decide +kernel
def t188645 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t188645_ok : checkTreeNode 12 85 14 [1,4,10,11,0,2,6,0,7,9,3] [13] [] t188645 = true := by
  decide +kernel
def t188644 : CertTree := (.conflictDup 3 5 8 10)
theorem t188644_ok : checkTreeNode 12 85 14 [1,4,0,7,13,2,6,10,11,9,3] [] [] t188644 = true := by
  decide +kernel
def t188643 : CertTree := (.conflictDup 2 4 8 10)
theorem t188643_ok : checkTreeNode 12 85 14 [1,4,13,7,0,2,6,10,11,9,3] [] [] t188643 = true := by
  decide +kernel
def t188642 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188642_ok : checkTreeNode 12 85 14 [1,4,0,7,0,2,6,10,11,9,3] [13] [] t188642 = true := by
  decide +kernel
def t161780 : CertTree := (.branch false t188663 [(2,t188664),(4,t188665)])
theorem t161780_ok : checkTreeNode 12 85 13 [1,4,0,11,0,2,6,12,9,7,3] [] [] t161780 = true := by
  dsimp only [t161780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188663_ok,t188664_ok,t188665_ok]
  decide +kernel
def t161779 : CertTree := (.branch false t188660 [(2,t188661),(7,t188662)])
theorem t161779_ok : checkTreeNode 12 85 13 [1,4,0,11,12,2,6,0,9,7,3] [] [] t161779 = true := by
  dsimp only [t161779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188660_ok,t188661_ok,t188662_ok]
  decide +kernel
def t161778 : CertTree := (.conflictDup 1 3 8 10)
theorem t161778_ok : checkTreeNode 12 85 13 [1,4,12,11,0,2,6,0,9,7,3] [] [] t161778 = true := by
  decide +kernel
def t161777 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161777_ok : checkTreeNode 12 85 13 [1,4,0,11,0,2,6,0,9,7,3] [12] [] t161777 = true := by
  decide +kernel
def t161776 : CertTree := (.branch false t188657 [(2,t188658),(4,t188659)])
theorem t161776_ok : checkTreeNode 12 85 13 [1,4,0,11,0,2,6,9,12,7,3] [] [] t161776 = true := by
  dsimp only [t161776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188657_ok,t188658_ok,t188659_ok]
  decide +kernel
def t161775 : CertTree := (.branch false t188654 [(2,t188655),(8,t188656)])
theorem t161775_ok : checkTreeNode 12 85 13 [1,4,0,11,12,2,6,9,0,7,3] [] [] t161775 = true := by
  dsimp only [t161775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188654_ok,t188655_ok,t188656_ok]
  decide +kernel
def t161774 : CertTree := (.conflictDup 0 3 5 8)
theorem t161774_ok : checkTreeNode 12 85 13 [1,4,12,11,0,2,6,9,0,7,3] [] [] t161774 = true := by
  decide +kernel
def t161773 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t161773_ok : checkTreeNode 12 85 13 [1,4,0,11,0,2,6,9,0,7,3] [12] [] t161773 = true := by
  decide +kernel
def t161772 : CertTree := (.conflictDup 6 8 8 10)
theorem t161772_ok : checkTreeNode 12 85 13 [1,4,0,9,0,2,6,12,11,7,3] [] [] t161772 = true := by
  decide +kernel
def t161771 : CertTree := (.conflictDup 3 5 8 11)
theorem t161771_ok : checkTreeNode 12 85 13 [1,4,0,9,12,2,6,0,11,7,3] [] [] t161771 = true := by
  decide +kernel
def t161770 : CertTree := (.conflictDup 2 4 8 11)
theorem t161770_ok : checkTreeNode 12 85 13 [1,4,12,9,0,2,6,0,11,7,3] [] [] t161770 = true := by
  decide +kernel
def t161769 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161769_ok : checkTreeNode 12 85 13 [1,4,0,9,0,2,6,0,11,7,3] [12] [] t161769 = true := by
  decide +kernel
def t161768 : CertTree := (.conflictDup 5 8 8 10)
theorem t161768_ok : checkTreeNode 12 85 13 [1,4,0,9,0,2,6,11,12,7,3] [] [] t161768 = true := by
  decide +kernel
def t161767 : CertTree := (.branch false t188651 [(2,t188652),(8,t188653)])
theorem t161767_ok : checkTreeNode 12 85 13 [1,4,0,9,12,2,6,11,0,7,3] [] [] t161767 = true := by
  dsimp only [t161767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188651_ok,t188652_ok,t188653_ok]
  decide +kernel
def t161766 : CertTree := (.conflictDup 0 3 6 8)
theorem t161766_ok : checkTreeNode 12 85 13 [1,4,12,9,0,2,6,11,0,7,3] [] [] t161766 = true := by
  decide +kernel
def t161765 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t161765_ok : checkTreeNode 12 85 13 [1,4,0,9,0,2,6,11,0,7,3] [12] [] t161765 = true := by
  decide +kernel
def t161764 : CertTree := (.conflictDup 3 6 8 11)
theorem t161764_ok : checkTreeNode 12 85 13 [1,4,0,9,11,2,6,0,12,7,3] [] [] t161764 = true := by
  decide +kernel
def t161763 : CertTree := (.conflictDup 3 5 5 8)
theorem t161763_ok : checkTreeNode 12 85 13 [1,4,0,9,11,2,6,12,0,7,3] [] [] t161763 = true := by
  decide +kernel
def t161762 : CertTree := (.dual 5 [(1,p 0x174c841c420c),(1,p 0x264210)] [])
theorem t161762_ok : checkTreeNode 12 85 13 [1,4,12,9,11,2,6,0,0,7,3] [] [] t161762 = true := by
  decide +kernel
def t161761 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t161761_ok : checkTreeNode 12 85 13 [1,4,0,9,11,2,6,0,0,7,3] [12] [] t161761 = true := by
  decide +kernel
def t161760 : CertTree := (.branch false t188648 [(4,t188649),(7,t188650)])
theorem t161760_ok : checkTreeNode 12 85 13 [1,4,11,9,0,2,6,0,12,7,3] [] [] t161760 = true := by
  dsimp only [t161760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188648_ok,t188649_ok,t188650_ok]
  decide +kernel
def t161759 : CertTree := (.conflictDup 2 4 5 8)
theorem t161759_ok : checkTreeNode 12 85 13 [1,4,11,9,0,2,6,12,0,7,3] [] [] t161759 = true := by
  decide +kernel
def t161758 : CertTree := (.conflictDup 2 4 4 7)
theorem t161758_ok : checkTreeNode 12 85 13 [1,4,11,9,12,2,6,0,0,7,3] [] [] t161758 = true := by
  decide +kernel
def t161757 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t161757_ok : checkTreeNode 12 85 13 [1,4,11,9,0,2,6,0,0,7,3] [12] [] t161757 = true := by
  decide +kernel
def t161756 : CertTree := (.branch false t188645 [(4,t188646),(7,t188647)])
theorem t161756_ok : checkTreeNode 12 85 13 [1,4,10,11,0,2,6,0,7,9,3] [] [] t161756 = true := by
  dsimp only [t161756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188645_ok,t188646_ok,t188647_ok]
  decide +kernel
def t161755 : CertTree := (.branch false t188642 [(2,t188643),(4,t188644)])
theorem t161755_ok : checkTreeNode 12 85 13 [1,4,0,7,0,2,6,10,11,9,3] [] [] t161755 = true := by
  dsimp only [t161755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188642_ok,t188643_ok,t188644_ok]
  decide +kernel
def t123692 : CertTree := (.conflictDup 5 8 8 11)
theorem t123692_ok : checkTreeNode 12 85 12 [1,4,0,0,0,2,6,11,9,7,3] [] [] t123692 = true := by
  decide +kernel
def t123691 : CertTree := (.conflictDup 4 7 8 11)
theorem t123691_ok : checkTreeNode 12 85 12 [1,4,0,0,11,2,6,0,9,7,3] [] [] t123691 = true := by
  decide +kernel
def t123690 : CertTree := (.branch false t161777 [(2,t161778),(4,t161779),(7,t161780)])
theorem t123690_ok : checkTreeNode 12 85 12 [1,4,0,11,0,2,6,0,9,7,3] [] [] t123690 = true := by
  dsimp only [t123690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161777_ok,t161778_ok,t161779_ok,t161780_ok]
  decide +kernel
def t123689 : CertTree := (.conflictDup 0 3 8 10)
theorem t123689_ok : checkTreeNode 12 85 12 [1,4,11,0,0,2,6,0,9,7,3] [] [] t123689 = true := by
  decide +kernel
def t123688 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t123688_ok : checkTreeNode 12 85 12 [1,4,0,0,0,2,6,0,9,7,3] [11] [] t123688 = true := by
  decide +kernel
def t123687 : CertTree := (.dual 10000 [(741,p 0x44f24418820c2),(740,p 0x3cd24418820c2),(371,p 0x3c91c318818c2)] [])
theorem t123687_ok : checkTreeNode 12 85 12 [1,4,0,0,0,2,6,9,11,7,3] [] [] t123687 = true := by
  decide +kernel
def t123686 : CertTree := (.dual 1 [(1,p 0x25291218c6)] [])
theorem t123686_ok : checkTreeNode 12 85 12 [1,4,0,0,11,2,6,9,0,7,3] [] [] t123686 = true := by
  decide +kernel
def t123685 : CertTree := (.branch false t161773 [(2,t161774),(4,t161775),(8,t161776)])
theorem t123685_ok : checkTreeNode 12 85 12 [1,4,0,11,0,2,6,9,0,7,3] [] [] t123685 = true := by
  dsimp only [t123685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161773_ok,t161774_ok,t161775_ok,t161776_ok]
  decide +kernel
def t123684 : CertTree := (.conflictDup 1 3 6 8)
theorem t123684_ok : checkTreeNode 12 85 12 [1,4,11,0,0,2,6,9,0,7,3] [] [] t123684 = true := by
  decide +kernel
def t123683 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t123683_ok : checkTreeNode 12 85 12 [1,4,0,0,0,2,6,9,0,7,3] [11] [] t123683 = true := by
  decide +kernel
def t123682 : CertTree := (.branch false t161769 [(2,t161770),(4,t161771),(7,t161772)])
theorem t123682_ok : checkTreeNode 12 85 12 [1,4,0,9,0,2,6,0,11,7,3] [] [] t123682 = true := by
  dsimp only [t123682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161769_ok,t161770_ok,t161771_ok,t161772_ok]
  decide +kernel
def t123681 : CertTree := (.branch false t161765 [(2,t161766),(4,t161767),(8,t161768)])
theorem t123681_ok : checkTreeNode 12 85 12 [1,4,0,9,0,2,6,11,0,7,3] [] [] t123681 = true := by
  dsimp only [t123681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161765_ok,t161766_ok,t161767_ok,t161768_ok]
  decide +kernel
def t123680 : CertTree := (.branch false t161761 [(2,t161762),(7,t161763),(8,t161764)])
theorem t123680_ok : checkTreeNode 12 85 12 [1,4,0,9,11,2,6,0,0,7,3] [] [] t123680 = true := by
  dsimp only [t123680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161761_ok,t161762_ok,t161763_ok,t161764_ok]
  decide +kernel
def t123679 : CertTree := (.branch false t161757 [(4,t161758),(7,t161759),(8,t161760)])
theorem t123679_ok : checkTreeNode 12 85 12 [1,4,11,9,0,2,6,0,0,7,3] [] [] t123679 = true := by
  dsimp only [t123679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161757_ok,t161758_ok,t161759_ok,t161760_ok]
  decide +kernel
def t123678 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123678_ok : checkTreeNode 12 85 12 [1,4,0,9,0,2,6,0,0,7,3] [11] [] t123678 = true := by
  decide +kernel
def t123677 : CertTree := (.conflictDup 5 8 8 11)
theorem t123677_ok : checkTreeNode 12 85 12 [1,4,0,10,0,2,6,11,7,9,3] [] [] t123677 = true := by
  decide +kernel
def t123676 : CertTree := (.conflictDup 4 7 8 11)
theorem t123676_ok : checkTreeNode 12 85 12 [1,4,0,10,11,2,6,0,7,9,3] [] [] t123676 = true := by
  decide +kernel
def t123675 : CertTree := (.conflictDup 0 3 8 10)
theorem t123675_ok : checkTreeNode 12 85 12 [1,4,11,10,0,2,6,0,7,9,3] [] [] t123675 = true := by
  decide +kernel
def t123674 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123674_ok : checkTreeNode 12 85 12 [1,4,0,10,0,2,6,0,7,9,3] [11] [] t123674 = true := by
  decide +kernel
def t123673 : CertTree := (.conflictDup 5 8 8 11)
theorem t123673_ok : checkTreeNode 12 85 12 [1,4,10,0,0,2,6,11,7,9,3] [] [] t123673 = true := by
  decide +kernel
def t123672 : CertTree := (.conflictDup 4 7 8 11)
theorem t123672_ok : checkTreeNode 12 85 12 [1,4,10,0,11,2,6,0,7,9,3] [] [] t123672 = true := by
  decide +kernel
def t123671 : CertTree := (.advance 9 11 t161756)
theorem t123671_ok : checkTreeNode 12 85 12 [1,4,10,11,0,2,6,0,7,9,3] [] [] t123671 = true := by
  dsimp only [t123671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161756_ok]
  decide +kernel
def t123670 : CertTree := (.dual 48 [(2,p 0x2e5a0e25062278c41852082902),(1,p 0x2e4a0e21061e68a41842082102),(2,p 0x2e420e21061e68841842082102),(3,p 0x1121071a2908),(1,p 0x2108162108)] [])
theorem t123670_ok : checkTreeNode 12 85 12 [1,4,10,0,0,2,6,0,7,9,3] [11] [] t123670 = true := by
  decide +kernel
def t123669 : CertTree := (.conflictDup 6 8 8 10)
theorem t123669_ok : checkTreeNode 12 85 12 [1,4,0,9,0,2,6,11,7,10,3] [] [] t123669 = true := by
  decide +kernel
def t123668 : CertTree := (.conflictDup 4 6 9 11)
theorem t123668_ok : checkTreeNode 12 85 12 [1,4,0,9,11,2,6,0,7,10,3] [] [] t123668 = true := by
  decide +kernel
def t123667 : CertTree := (.conflictDup 2 4 8 11)
theorem t123667_ok : checkTreeNode 12 85 12 [1,4,11,9,0,2,6,0,7,10,3] [] [] t123667 = true := by
  decide +kernel
def t123666 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123666_ok : checkTreeNode 12 85 12 [1,4,0,9,0,2,6,0,7,10,3] [11] [] t123666 = true := by
  decide +kernel
def t123665 : CertTree := (.conflictDup 5 8 8 10)
theorem t123665_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,6,11,10,9,3] [] [] t123665 = true := by
  decide +kernel
def t123664 : CertTree := (.conflictDup 4 7 8 10)
theorem t123664_ok : checkTreeNode 12 85 12 [1,4,0,7,11,2,6,0,10,9,3] [] [] t123664 = true := by
  decide +kernel
def t123663 : CertTree := (.conflictDup 1 4 8 11)
theorem t123663_ok : checkTreeNode 12 85 12 [1,4,11,7,0,2,6,0,10,9,3] [] [] t123663 = true := by
  decide +kernel
def t123662 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123662_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,6,0,10,9,3] [11] [] t123662 = true := by
  decide +kernel
def t123661 : CertTree := (.advance 9 11 t161755)
theorem t123661_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,6,10,11,9,3] [] [] t123661 = true := by
  dsimp only [t123661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161755_ok]
  decide +kernel
def t123660 : CertTree := (.conflictDup 3 5 5 8)
theorem t123660_ok : checkTreeNode 12 85 12 [1,4,0,7,11,2,6,10,0,9,3] [] [] t123660 = true := by
  decide +kernel
def t123659 : CertTree := (.conflictDup 0 3 6 8)
theorem t123659_ok : checkTreeNode 12 85 12 [1,4,11,7,0,2,6,10,0,9,3] [] [] t123659 = true := by
  decide +kernel
def t123658 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t123658_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,6,10,0,9,3] [11] [] t123658 = true := by
  decide +kernel
def t123657 : CertTree := (.conflictDup 5 8 8 10)
theorem t123657_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,6,11,9,10,3] [] [] t123657 = true := by
  decide +kernel
def t123656 : CertTree := (.conflictDup 4 6 9 11)
theorem t123656_ok : checkTreeNode 12 85 12 [1,4,0,7,11,2,6,0,9,10,3] [] [] t123656 = true := by
  decide +kernel
def t123655 : CertTree := (.conflictDup 1 4 8 11)
theorem t123655_ok : checkTreeNode 12 85 12 [1,4,11,7,0,2,6,0,9,10,3] [] [] t123655 = true := by
  decide +kernel
def t123654 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123654_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,6,0,9,10,3] [11] [] t123654 = true := by
  decide +kernel
def t123653 : CertTree := (.dual 9999 [(145,p 0x2641483c718838c2),(869,p 0x1e394824418820c2),(435,p 0x1e314824418820c2)] [])
theorem t123653_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,6,9,11,10,3] [] [] t123653 = true := by
  decide +kernel
def t123652 : CertTree := (.conflictDup 4 6 9 11)
theorem t123652_ok : checkTreeNode 12 85 12 [1,4,0,7,11,2,6,9,0,10,3] [] [] t123652 = true := by
  decide +kernel
def t123651 : CertTree := (.conflictDup 1 3 6 8)
theorem t123651_ok : checkTreeNode 12 85 12 [1,4,11,7,0,2,6,9,0,10,3] [] [] t123651 = true := by
  decide +kernel
def t123650 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t123650_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,6,9,0,10,3] [11] [] t123650 = true := by
  decide +kernel
def t86621 : CertTree := (.branch false t123688 [(2,t123689),(3,t123690),(4,t123691),(7,t123692)])
theorem t86621_ok : checkTreeNode 12 85 11 [1,4,0,0,0,2,6,0,9,7,3] [] [] t86621 = true := by
  dsimp only [t86621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123688_ok,t123689_ok,t123690_ok,t123691_ok,t123692_ok]
  decide +kernel
def t86620 : CertTree := (.branch false t123683 [(2,t123684),(3,t123685),(4,t123686),(8,t123687)])
theorem t86620_ok : checkTreeNode 12 85 11 [1,4,0,0,0,2,6,9,0,7,3] [] [] t86620 = true := by
  dsimp only [t86620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123683_ok,t123684_ok,t123685_ok,t123686_ok,t123687_ok]
  decide +kernel
def t86619 : CertTree := (.branch false t123678 [(2,t123679),(4,t123680),(7,t123681),(8,t123682)])
theorem t86619_ok : checkTreeNode 12 85 11 [1,4,0,9,0,2,6,0,0,7,3] [] [] t86619 = true := by
  dsimp only [t86619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123678_ok,t123679_ok,t123680_ok,t123681_ok,t123682_ok]
  decide +kernel
def t86618 : CertTree := (.conflictDup 6 8 8 10)
theorem t86618_ok : checkTreeNode 12 85 11 [1,4,0,0,0,2,6,10,7,9,3] [] [] t86618 = true := by
  decide +kernel
def t86617 : CertTree := (.conflictDup 4 6 9 11)
theorem t86617_ok : checkTreeNode 12 85 11 [1,4,0,0,10,2,6,0,7,9,3] [] [] t86617 = true := by
  decide +kernel
def t86616 : CertTree := (.branch false t123674 [(2,t123675),(4,t123676),(7,t123677)])
theorem t86616_ok : checkTreeNode 12 85 11 [1,4,0,10,0,2,6,0,7,9,3] [] [] t86616 = true := by
  dsimp only [t86616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123674_ok,t123675_ok,t123676_ok,t123677_ok]
  decide +kernel
def t86615 : CertTree := (.branch false t123670 [(3,t123671),(4,t123672),(7,t123673)])
theorem t86615_ok : checkTreeNode 12 85 11 [1,4,10,0,0,2,6,0,7,9,3] [] [] t86615 = true := by
  dsimp only [t86615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123670_ok,t123671_ok,t123672_ok,t123673_ok]
  decide +kernel
def t86614 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t86614_ok : checkTreeNode 12 85 11 [1,4,0,0,0,2,6,0,7,9,3] [10] [] t86614 = true := by
  decide +kernel
def t86613 : CertTree := (.conflictDup 4 7 8 10)
theorem t86613_ok : checkTreeNode 12 85 11 [1,4,0,0,9,2,6,0,7,10,3] [] [] t86613 = true := by
  decide +kernel
def t86612 : CertTree := (.conflictDup 4 7 7 9)
theorem t86612_ok : checkTreeNode 12 85 11 [1,4,0,0,9,2,6,10,7,0,3] [] [] t86612 = true := by
  decide +kernel
def t86611 : CertTree := (.dual 10004 [(556,p 0xb96a4972d071683094144a083c718838c2),(277,p 0x2e5a924c841c420c24418820c2)] [])
theorem t86611_ok : checkTreeNode 12 85 11 [1,4,0,10,9,2,6,0,7,0,3] [] [] t86611 = true := by
  decide +kernel
def t86610 : CertTree := (.dual 3335 [(139,p 0xb96a4972d0716830941488e41872083902),(972,p 0x16a5084202108)] [])
theorem t86610_ok : checkTreeNode 12 85 11 [1,4,10,0,9,2,6,0,7,0,3] [] [] t86610 = true := by
  decide +kernel
def t86609 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t86609_ok : checkTreeNode 12 85 11 [1,4,0,0,9,2,6,0,7,0,3] [10] [] t86609 = true := by
  decide +kernel
def t86608 : CertTree := (.branch false t123666 [(2,t123667),(4,t123668),(7,t123669)])
theorem t86608_ok : checkTreeNode 12 85 11 [1,4,0,9,0,2,6,0,7,10,3] [] [] t86608 = true := by
  dsimp only [t86608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123666_ok,t123667_ok,t123668_ok,t123669_ok]
  decide +kernel
def t86607 : CertTree := (.dual 10003 [(556,p 0x2e5a922d4822414824418820c2),(1111,p 0x2e5a922d481e314824418820c2)] [])
theorem t86607_ok : checkTreeNode 12 85 11 [1,4,0,9,0,2,6,10,7,0,3] [] [] t86607 = true := by
  decide +kernel
def t86606 : CertTree := (.dual 10004 [(556,p 0xb96a4972d071683094144a083c718838c2),(277,p 0x2e5a924c841c420c24418820c2)] [])
theorem t86606_ok : checkTreeNode 12 85 11 [1,4,0,9,10,2,6,0,7,0,3] [] [] t86606 = true := by
  decide +kernel
def t86605 : CertTree := (.dual 10 [(1,p 0x172d49264a0e25061e3148),(1,p 0x172d4926420e21061e3148)] [])
theorem t86605_ok : checkTreeNode 12 85 11 [1,4,10,9,0,2,6,0,7,0,3] [] [] t86605 = true := by
  decide +kernel
def t86604 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t86604_ok : checkTreeNode 12 85 11 [1,4,0,9,0,2,6,0,7,0,3] [10] [] t86604 = true := by
  decide +kernel
def t86603 : CertTree := (.conflictDup 1 3 9 11)
theorem t86603_ok : checkTreeNode 12 85 11 [1,4,9,0,0,2,6,0,7,10,3] [] [] t86603 = true := by
  decide +kernel
def t86602 : CertTree := (.dual 10001 [(127,p 0xb96a48b5205a8e2d462a98e41872083902),(126,p 0xb96a48b5205a8e2d462678c41862083102),(253,p 0x2e5a922d481e68a41842082102),(633,p 0x2e5a922d481e68841842082102),(507,p 0x172d491a2108)] [])
theorem t86602_ok : checkTreeNode 12 85 11 [1,4,9,0,0,2,6,10,7,0,3] [] [] t86602 = true := by
  decide +kernel
def t86601 : CertTree := (.dual 3335 [(139,p 0xb96a4972d0716830941488e41872083902),(972,p 0x16a5084202108)] [])
theorem t86601_ok : checkTreeNode 12 85 11 [1,4,9,0,10,2,6,0,7,0,3] [] [] t86601 = true := by
  decide +kernel
def t86600 : CertTree := (.dual 10 [(1,p 0x172d49264a0e25061e3148),(1,p 0x172d4926420e21061e3148)] [])
theorem t86600_ok : checkTreeNode 12 85 11 [1,4,9,10,0,2,6,0,7,0,3] [] [] t86600 = true := by
  decide +kernel
def t86599 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t86599_ok : checkTreeNode 12 85 11 [1,4,9,0,0,2,6,0,7,0,3] [10] [] t86599 = true := by
  decide +kernel
def t86598 : CertTree := (.branch false t123662 [(2,t123663),(4,t123664),(7,t123665)])
theorem t86598_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,6,0,10,9,3] [] [] t86598 = true := by
  dsimp only [t86598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123662_ok,t123663_ok,t123664_ok,t123665_ok]
  decide +kernel
def t86597 : CertTree := (.branch false t123658 [(2,t123659),(4,t123660),(8,t123661)])
theorem t86597_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,6,10,0,9,3] [] [] t86597 = true := by
  dsimp only [t86597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123658_ok,t123659_ok,t123660_ok,t123661_ok]
  decide +kernel
def t86596 : CertTree := (.conflictDup 4 6 9 11)
theorem t86596_ok : checkTreeNode 12 85 11 [1,4,0,7,10,2,6,0,0,9,3] [] [] t86596 = true := by
  decide +kernel
def t86595 : CertTree := (.dual 5 [(1,p 0xba6420e21061e3148)] [])
theorem t86595_ok : checkTreeNode 12 85 11 [1,4,10,7,0,2,6,0,0,9,3] [] [] t86595 = true := by
  decide +kernel
def t86594 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t86594_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,6,0,0,9,3] [10] [] t86594 = true := by
  decide +kernel
def t86593 : CertTree := (.branch false t123654 [(2,t123655),(4,t123656),(7,t123657)])
theorem t86593_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,6,0,9,10,3] [] [] t86593 = true := by
  dsimp only [t86593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123654_ok,t123655_ok,t123656_ok,t123657_ok]
  decide +kernel
def t86592 : CertTree := (.dual 10003 [(556,p 0x2e5a922d4822414824418820c2),(1111,p 0x2e5a922d481e314824418820c2)] [])
theorem t86592_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,6,10,9,0,3] [] [] t86592 = true := by
  decide +kernel
def t86591 : CertTree := (.dual 10004 [(556,p 0xb96a4972d071683094144a083c718838c2),(277,p 0x2e5a924c841c420c24418820c2)] [])
theorem t86591_ok : checkTreeNode 12 85 11 [1,4,0,7,10,2,6,0,9,0,3] [] [] t86591 = true := by
  decide +kernel
def t86590 : CertTree := (.dual 5 [(1,p 0x172d4926420e21061e3148)] [])
theorem t86590_ok : checkTreeNode 12 85 11 [1,4,10,7,0,2,6,0,9,0,3] [] [] t86590 = true := by
  decide +kernel
def t86589 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t86589_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,6,0,9,0,3] [10] [] t86589 = true := by
  decide +kernel
def t86588 : CertTree := (.branch false t123650 [(2,t123651),(4,t123652),(8,t123653)])
theorem t86588_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,6,9,0,10,3] [] [] t86588 = true := by
  dsimp only [t86588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123650_ok,t123651_ok,t123652_ok,t123653_ok]
  decide +kernel
def t86587 : CertTree := (.dual 10003 [(556,p 0x2e5a922d4822414824418820c2),(1111,p 0x2e5a922d481e314824418820c2)] [])
theorem t86587_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,6,9,10,0,3] [] [] t86587 = true := by
  decide +kernel
def t86586 : CertTree := (.conflictDup 3 5 5 8)
theorem t86586_ok : checkTreeNode 12 85 11 [1,4,0,7,10,2,6,9,0,0,3] [] [] t86586 = true := by
  decide +kernel
def t86585 : CertTree := (.conflictDup 0 3 6 8)
theorem t86585_ok : checkTreeNode 12 85 11 [1,4,10,7,0,2,6,9,0,0,3] [] [] t86585 = true := by
  decide +kernel
def t86584 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t86584_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,6,9,0,0,3] [10] [] t86584 = true := by
  decide +kernel
def t50718 : CertTree := (.advance 9 11 t86621)
theorem t50718_ok : checkTreeNode 12 85 10 [1,4,0,0,0,2,6,0,9,7,3] [] [] t50718 = true := by
  dsimp only [t50718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86621_ok]
  decide +kernel
def t50717 : CertTree := (.advance 9 11 t86620)
theorem t50717_ok : checkTreeNode 12 85 10 [1,4,0,0,0,2,6,9,0,7,3] [] [] t50717 = true := by
  dsimp only [t50717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86620_ok]
  decide +kernel
def t50716 : CertTree := (.dual 3 [(1,p 0x5d1210710830d1c318818c2)] [])
theorem t50716_ok : checkTreeNode 12 85 10 [1,4,0,0,9,2,6,0,0,7,3] [] [] t50716 = true := by
  decide +kernel
def t50715 : CertTree := (.advance 9 11 t86619)
theorem t50715_ok : checkTreeNode 12 85 10 [1,4,0,9,0,2,6,0,0,7,3] [] [] t50715 = true := by
  dsimp only [t50715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86619_ok]
  decide +kernel
def t50714 : CertTree := (.dual 2 [(1,p 0x1321081a2108),(1,p 0x4c84202108)] [])
theorem t50714_ok : checkTreeNode 12 85 10 [1,4,9,0,0,2,6,0,0,7,3] [] [] t50714 = true := by
  decide +kernel
def t50713 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t50713_ok : checkTreeNode 12 85 10 [1,4,0,0,0,2,6,0,0,7,3] [9] [] t50713 = true := by
  decide +kernel
def t50712 : CertTree := (.branch false t86614 [(2,t86615),(3,t86616),(4,t86617),(7,t86618)])
theorem t50712_ok : checkTreeNode 12 85 10 [1,4,0,0,0,2,6,0,7,9,3] [] [] t50712 = true := by
  dsimp only [t50712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86614_ok,t86615_ok,t86616_ok,t86617_ok,t86618_ok]
  decide +kernel
def t50711 : CertTree := (.dual 10001 [(127,p 0x172d4916a40b51c5a8c5533c718838c2),(126,p 0x172d4916a40b51c5a8c4cf34618830c2),(253,p 0x5cb5245a903cd2c418820c2),(633,p 0x5cb5245a903cd24418820c2),(507,p 0x172d491a48e18c4)] [])
theorem t50711_ok : checkTreeNode 12 85 10 [1,4,0,0,0,2,6,9,7,0,3] [] [] t50711 = true := by
  decide +kernel
def t50710 : CertTree := (.branch false t86609 [(2,t86610),(3,t86611),(7,t86612),(9,t86613)])
theorem t50710_ok : checkTreeNode 12 85 10 [1,4,0,0,9,2,6,0,7,0,3] [] [] t50710 = true := by
  dsimp only [t50710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86609_ok,t86610_ok,t86611_ok,t86612_ok,t86613_ok]
  decide +kernel
def t50709 : CertTree := (.branch false t86604 [(2,t86605),(4,t86606),(7,t86607),(9,t86608)])
theorem t50709_ok : checkTreeNode 12 85 10 [1,4,0,9,0,2,6,0,7,0,3] [] [] t50709 = true := by
  dsimp only [t50709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86604_ok,t86605_ok,t86606_ok,t86607_ok,t86608_ok]
  decide +kernel
def t50708 : CertTree := (.branch false t86599 [(3,t86600),(4,t86601),(7,t86602),(9,t86603)])
theorem t50708_ok : checkTreeNode 12 85 10 [1,4,9,0,0,2,6,0,7,0,3] [] [] t50708 = true := by
  dsimp only [t50708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86599_ok,t86600_ok,t86601_ok,t86602_ok,t86603_ok]
  decide +kernel
def t50707 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t50707_ok : checkTreeNode 12 85 10 [1,4,0,0,0,2,6,0,7,0,3] [9] [] t50707 = true := by
  decide +kernel
def t50706 : CertTree := (.branch false t86594 [(2,t86595),(4,t86596),(7,t86597),(8,t86598)])
theorem t50706_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,6,0,0,9,3] [] [] t50706 = true := by
  dsimp only [t50706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86594_ok,t86595_ok,t86596_ok,t86597_ok,t86598_ok]
  decide +kernel
def t50705 : CertTree := (.branch false t86589 [(2,t86590),(4,t86591),(7,t86592),(9,t86593)])
theorem t50705_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,6,0,9,0,3] [] [] t50705 = true := by
  dsimp only [t50705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86589_ok,t86590_ok,t86591_ok,t86592_ok,t86593_ok]
  decide +kernel
def t50704 : CertTree := (.branch false t86584 [(2,t86585),(4,t86586),(8,t86587),(9,t86588)])
theorem t50704_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,6,9,0,0,3] [] [] t50704 = true := by
  dsimp only [t50704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86584_ok,t86585_ok,t86586_ok,t86587_ok,t86588_ok]
  decide +kernel
def t50703 : CertTree := (.dual 10004 [(556,p 0x175d72d071683094144a083c718838c2),(277,p 0x5d74c841c420c24418820c2),(1111,p 0x2a4a52)] [])
theorem t50703_ok : checkTreeNode 12 85 10 [1,4,0,7,9,2,6,0,0,0,3] [] [] t50703 = true := by
  decide +kernel
def t50702 : CertTree := (.dual 5 [(1,p 0x2eba6420e21061e3148)] [])
theorem t50702_ok : checkTreeNode 12 85 10 [1,4,9,7,0,2,6,0,0,0,3] [] [] t50702 = true := by
  decide +kernel
def t50701 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t50701_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,6,0,0,0,3] [9] [] t50701 = true := by
  decide +kernel
def t26453 : CertTree := (.branch false t50713 [(2,t50714),(3,t50715),(4,t50716),(7,t50717),(8,t50718)])
theorem t26453_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,6,0,0,7,3] [] [] t26453 = true := by
  dsimp only [t26453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50713_ok,t50714_ok,t50715_ok,t50716_ok,t50717_ok,t50718_ok]
  decide +kernel
def t26452 : CertTree := (.branch false t50707 [(2,t50708),(3,t50709),(4,t50710),(7,t50711),(9,t50712)])
theorem t26452_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,6,0,7,0,3] [] [] t26452 = true := by
  dsimp only [t26452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50707_ok,t50708_ok,t50709_ok,t50710_ok,t50711_ok,t50712_ok]
  decide +kernel
def t26451 : CertTree := (.branch false t50701 [(2,t50702),(4,t50703),(7,t50704),(8,t50705),(9,t50706)])
theorem t26451_ok : checkTreeNode 12 85 9 [1,4,0,7,0,2,6,0,0,0,3] [] [] t26451 = true := by
  dsimp only [t26451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50701_ok,t50702_ok,t50703_ok,t50704_ok,t50705_ok,t50706_ok]
  decide +kernel
def t13114 : CertTree := (.advance 5 7 t26453)
theorem t13114_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,6,0,0,7,3] [] [] t13114 = true := by
  dsimp only [t13114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26453_ok]
  decide +kernel
def t13113 : CertTree := (.advance 5 7 t26452)
theorem t13113_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,6,0,7,0,3] [] [] t13113 = true := by
  dsimp only [t13113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26452_ok]
  decide +kernel
def t13112 : CertTree := (.dual 9 [(1,p 0x2eb96940949c4a4c44f24418820c2),(1,p 0x2e4a523491c318818c2),(1,p 0xa5282108)] [])
theorem t13112_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,6,7,0,0,3] [] [] t13112 = true := by
  decide +kernel
def t13111 : CertTree := (.dual 9997 [(370,p 0x2ebae5a0e2d061682913c718838c2),(371,p 0x175d3210710830d1c318818c2),(370,p 0xbae890838d1c318818c2),(370,p 0xbae890838b1c318818c2),(371,p 0xbaa890838b1c318818c2)] [])
theorem t13111_ok : checkTreeNode 12 85 8 [1,4,0,0,7,2,6,0,0,0,3] [] [] t13111 = true := by
  decide +kernel
def t13110 : CertTree := (.advance 5 7 t26451)
theorem t13110_ok : checkTreeNode 12 85 8 [1,4,0,7,0,2,6,0,0,0,3] [] [] t13110 = true := by
  dsimp only [t13110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26451_ok]
  decide +kernel
def t13109 : CertTree := (.dual 20 [(2,p 0x2eba64a0e25061e68841842082102),(1,p 0x2eba6420e21061a48841842082102),(4,p 0x5d321081a2108)] [])
theorem t13109_ok : checkTreeNode 12 85 8 [1,4,7,0,0,2,6,0,0,0,3] [] [] t13109 = true := by
  decide +kernel
def t13108 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t13108_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,6,0,0,0,3] [7] [] t13108 = true := by
  decide +kernel
def t5779 : CertTree := (.branch false t13108 [(2,t13109),(3,t13110),(4,t13111),(7,t13112),(8,t13113),(9,t13114)])
theorem t5779_ok : checkTreeNode 12 85 7 [1,4,0,0,0,2,6,0,0,0,3] [] [] t5779 = true := by
  dsimp only [t5779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13108_ok,t13109_ok,t13110_ok,t13111_ok,t13112_ok,t13113_ok,t13114_ok]
  decide +kernel
end Pure12L85
