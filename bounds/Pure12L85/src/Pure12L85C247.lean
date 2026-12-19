import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210385 : CertTree := (.conflictDup 4 7 8 11)
theorem t210385_ok : checkTreeNode 12 85 17 [1,7,11,15,10,3,9,5,16,2,4] [] [] t210385 = true := by
  decide +kernel
def t210384 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210384_ok : checkTreeNode 12 85 17 [1,7,11,15,10,3,9,5,0,2,4] [16] [] t210384 = true := by
  decide +kernel
def t208807 : CertTree := (.conflictDup 5 8 8 10)
theorem t208807_ok : checkTreeNode 12 85 16 [1,7,11,0,10,3,9,5,15,2,4] [] [] t208807 = true := by
  decide +kernel
def t208806 : CertTree := (.branch false t210384 [(8,t210385)])
theorem t208806_ok : checkTreeNode 12 85 16 [1,7,11,15,10,3,9,5,0,2,4] [] [] t208806 = true := by
  dsimp only [t208806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210384_ok,t210385_ok]
  decide +kernel
def t208805 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208805_ok : checkTreeNode 12 85 16 [1,7,11,0,10,3,9,5,0,2,4] [15] [] t208805 = true := by
  decide +kernel
def t208804 : CertTree := (.conflictDup 2 4 8 11)
theorem t208804_ok : checkTreeNode 12 85 16 [1,7,11,10,13,3,9,5,15,2,4] [] [] t208804 = true := by
  decide +kernel
def t208803 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208803_ok : checkTreeNode 12 85 16 [1,7,11,10,13,3,9,5,0,2,4] [15] [] t208803 = true := by
  decide +kernel
def t203417 : CertTree := (.branch false t208805 [(3,t208806),(8,t208807)])
theorem t203417_ok : checkTreeNode 12 85 15 [1,7,11,0,10,3,9,5,0,2,4] [] [] t203417 = true := by
  dsimp only [t203417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208805_ok,t208806_ok,t208807_ok]
  decide +kernel
def t203416 : CertTree := (.branch false t208803 [(8,t208804)])
theorem t203416_ok : checkTreeNode 12 85 15 [1,7,11,10,13,3,9,5,0,2,4] [] [] t203416 = true := by
  dsimp only [t203416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208803_ok,t208804_ok]
  decide +kernel
def t203415 : CertTree := (.conflictDup 3 5 8 11)
theorem t203415_ok : checkTreeNode 12 85 15 [1,7,0,11,9,3,10,5,14,2,4] [] [] t203415 = true := by
  decide +kernel
def t203414 : CertTree := (.conflictDup 0 3 4 7)
theorem t203414_ok : checkTreeNode 12 85 15 [1,7,14,11,9,3,10,5,0,2,4] [] [] t203414 = true := by
  decide +kernel
def t203413 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203413_ok : checkTreeNode 12 85 15 [1,7,0,11,9,3,10,5,0,2,4] [14] [] t203413 = true := by
  decide +kernel
def t190779 : CertTree := (.conflictDup 0 3 8 11)
theorem t190779_ok : checkTreeNode 12 85 14 [1,10,8,7,0,3,9,5,13,2,4] [] [] t190779 = true := by
  decide +kernel
def t190778 : CertTree := (.conflictDup 1 4 4 7)
theorem t190778_ok : checkTreeNode 12 85 14 [1,10,8,7,13,3,9,5,0,2,4] [] [] t190778 = true := by
  decide +kernel
def t190777 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t190777_ok : checkTreeNode 12 85 14 [1,10,8,7,0,3,9,5,0,2,4] [13] [] t190777 = true := by
  decide +kernel
def t190776 : CertTree := (.advance 6 8 t203417)
theorem t190776_ok : checkTreeNode 12 85 14 [1,7,11,0,10,3,9,5,0,2,4] [] [] t190776 = true := by
  dsimp only [t190776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203417_ok]
  decide +kernel
def t190775 : CertTree := (.conflictDup 0 3 8 11)
theorem t190775_ok : checkTreeNode 12 85 14 [1,7,11,10,0,3,9,5,13,2,4] [] [] t190775 = true := by
  decide +kernel
def t190774 : CertTree := (.advance 6 8 t203416)
theorem t190774_ok : checkTreeNode 12 85 14 [1,7,11,10,13,3,9,5,0,2,4] [] [] t190774 = true := by
  dsimp only [t190774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203416_ok]
  decide +kernel
def t190773 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t190773_ok : checkTreeNode 12 85 14 [1,7,11,10,0,3,9,5,0,2,4] [13] [] t190773 = true := by
  decide +kernel
def t190772 : CertTree := (.branch false t203413 [(2,t203414),(8,t203415)])
theorem t190772_ok : checkTreeNode 12 85 14 [1,7,0,11,9,3,10,5,0,2,4] [] [] t190772 = true := by
  dsimp only [t190772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203413_ok,t203414_ok,t203415_ok]
  decide +kernel
def t190771 : CertTree := (.conflictDup 5 8 8 11)
theorem t190771_ok : checkTreeNode 12 85 14 [1,7,10,0,9,3,11,5,13,2,4] [] [] t190771 = true := by
  decide +kernel
def t190770 : CertTree := (.conflictDup 2 4 4 7)
theorem t190770_ok : checkTreeNode 12 85 14 [1,7,10,13,9,3,11,5,0,2,4] [] [] t190770 = true := by
  decide +kernel
def t190769 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t190769_ok : checkTreeNode 12 85 14 [1,7,10,0,9,3,11,5,0,2,4] [13] [] t190769 = true := by
  decide +kernel
def t190768 : CertTree := (.conflictDup 3 5 7 10)
theorem t190768_ok : checkTreeNode 12 85 14 [1,7,10,11,9,3,0,5,13,2,4] [] [] t190768 = true := by
  decide +kernel
def t190767 : CertTree := (.conflictDup 0 3 6 8)
theorem t190767_ok : checkTreeNode 12 85 14 [1,7,10,11,9,3,13,5,0,2,4] [] [] t190767 = true := by
  decide +kernel
def t190766 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t190766_ok : checkTreeNode 12 85 14 [1,7,10,11,9,3,0,5,0,2,4] [13] [] t190766 = true := by
  decide +kernel
def t165702 : CertTree := (.conflictDup 3 5 8 11)
theorem t165702_ok : checkTreeNode 12 85 13 [1,8,0,11,7,3,0,5,12,2,4] [] [] t165702 = true := by
  decide +kernel
def t165701 : CertTree := (.dual 14 [(1,p 0x172d2816938b498524a3c618830c2)] [])
theorem t165701_ok : checkTreeNode 12 85 13 [1,8,0,11,7,3,12,5,0,2,4] [] [] t165701 = true := by
  decide +kernel
def t165700 : CertTree := (.conflictDup 0 3 3 6)
theorem t165700_ok : checkTreeNode 12 85 13 [1,8,12,11,7,3,0,5,0,2,4] [] [] t165700 = true := by
  decide +kernel
def t165699 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t165699_ok : checkTreeNode 12 85 13 [1,8,0,11,7,3,0,5,0,2,4] [12] [] t165699 = true := by
  decide +kernel
def t165698 : CertTree := (.conflictDup 1 3 7 10)
theorem t165698_ok : checkTreeNode 12 85 13 [1,8,11,0,7,3,0,5,12,2,4] [] [] t165698 = true := by
  decide +kernel
def t165697 : CertTree := (.conflictDup 0 3 5 8)
theorem t165697_ok : checkTreeNode 12 85 13 [1,8,11,0,7,3,12,5,0,2,4] [] [] t165697 = true := by
  decide +kernel
def t165696 : CertTree := (.conflictDup 1 3 3 5)
theorem t165696_ok : checkTreeNode 12 85 13 [1,8,11,12,7,3,0,5,0,2,4] [] [] t165696 = true := by
  decide +kernel
def t165695 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165695_ok : checkTreeNode 12 85 13 [1,8,11,0,7,3,0,5,0,2,4] [12] [] t165695 = true := by
  decide +kernel
def t165694 : CertTree := (.conflictDup 3 6 8 11)
theorem t165694_ok : checkTreeNode 12 85 13 [1,9,0,7,8,3,0,5,12,2,4] [] [] t165694 = true := by
  decide +kernel
def t165693 : CertTree := (.conflictDup 3 5 5 7)
theorem t165693_ok : checkTreeNode 12 85 13 [1,9,0,7,8,3,12,5,0,2,4] [] [] t165693 = true := by
  decide +kernel
def t165692 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t165692_ok : checkTreeNode 12 85 13 [1,9,12,7,8,3,0,5,0,2,4] [] [] t165692 = true := by
  decide +kernel
def t165691 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t165691_ok : checkTreeNode 12 85 13 [1,9,0,7,8,3,0,5,0,2,4] [12] [] t165691 = true := by
  decide +kernel
def t165690 : CertTree := (.branch false t190777 [(4,t190778),(8,t190779)])
theorem t165690_ok : checkTreeNode 12 85 13 [1,10,8,7,0,3,9,5,0,2,4] [] [] t165690 = true := by
  dsimp only [t165690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190777_ok,t190778_ok,t190779_ok]
  decide +kernel
def t165689 : CertTree := (.conflictDup 0 3 8 11)
theorem t165689_ok : checkTreeNode 12 85 13 [1,9,8,7,0,3,11,5,12,2,4] [] [] t165689 = true := by
  decide +kernel
def t165688 : CertTree := (.conflictDup 3 5 5 8)
theorem t165688_ok : checkTreeNode 12 85 13 [1,9,8,7,12,3,11,5,0,2,4] [] [] t165688 = true := by
  decide +kernel
def t165687 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t165687_ok : checkTreeNode 12 85 13 [1,9,8,7,0,3,11,5,0,2,4] [12] [] t165687 = true := by
  decide +kernel
def t165686 : CertTree := (.conflictDup 0 3 7 9)
theorem t165686_ok : checkTreeNode 12 85 13 [1,9,7,0,8,3,0,5,12,2,4] [] [] t165686 = true := by
  decide +kernel
def t165685 : CertTree := (.conflictDup 0 3 6 8)
theorem t165685_ok : checkTreeNode 12 85 13 [1,9,7,0,8,3,12,5,0,2,4] [] [] t165685 = true := by
  decide +kernel
def t165684 : CertTree := (.dual 6 [(1,p 0x2e5a5044839841ca)] [])
theorem t165684_ok : checkTreeNode 12 85 13 [1,9,7,12,8,3,0,5,0,2,4] [] [] t165684 = true := by
  decide +kernel
def t165683 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165683_ok : checkTreeNode 12 85 13 [1,9,7,0,8,3,0,5,0,2,4] [12] [] t165683 = true := by
  decide +kernel
def t165682 : CertTree := (.conflictDup 2 4 8 11)
theorem t165682_ok : checkTreeNode 12 85 13 [1,8,7,11,10,3,0,5,12,2,4] [] [] t165682 = true := by
  decide +kernel
def t165681 : CertTree := (.conflictDup 1 3 5 7)
theorem t165681_ok : checkTreeNode 12 85 13 [1,8,7,11,10,3,12,5,0,2,4] [] [] t165681 = true := by
  decide +kernel
def t165680 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165680_ok : checkTreeNode 12 85 13 [1,8,7,11,10,3,0,5,0,2,4] [12] [] t165680 = true := by
  decide +kernel
def t165679 : CertTree := (.conflictDup 4 6 8 10)
theorem t165679_ok : checkTreeNode 12 85 13 [1,8,7,10,11,3,0,5,12,2,4] [] [] t165679 = true := by
  decide +kernel
def t165678 : CertTree := (.conflictDup 2 4 6 8)
theorem t165678_ok : checkTreeNode 12 85 13 [1,8,7,10,11,3,12,5,0,2,4] [] [] t165678 = true := by
  decide +kernel
def t165677 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165677_ok : checkTreeNode 12 85 13 [1,8,7,10,11,3,0,5,0,2,4] [12] [] t165677 = true := by
  decide +kernel
def t165676 : CertTree := (.advance 4 6 t190776)
theorem t165676_ok : checkTreeNode 12 85 13 [1,7,11,0,10,3,9,5,0,2,4] [] [] t165676 = true := by
  dsimp only [t165676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190776_ok]
  decide +kernel
def t165675 : CertTree := (.branch false t190773 [(4,t190774),(8,t190775)])
theorem t165675_ok : checkTreeNode 12 85 13 [1,7,11,10,0,3,9,5,0,2,4] [] [] t165675 = true := by
  dsimp only [t165675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190773_ok,t190774_ok,t190775_ok]
  decide +kernel
def t165674 : CertTree := (.advance 5 7 t190772)
theorem t165674_ok : checkTreeNode 12 85 13 [1,7,0,11,9,3,10,5,0,2,4] [] [] t165674 = true := by
  dsimp only [t165674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190772_ok]
  decide +kernel
def t165673 : CertTree := (.branch false t190769 [(3,t190770),(8,t190771)])
theorem t165673_ok : checkTreeNode 12 85 13 [1,7,10,0,9,3,11,5,0,2,4] [] [] t165673 = true := by
  dsimp only [t165673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190769_ok,t190770_ok,t190771_ok]
  decide +kernel
def t165672 : CertTree := (.branch false t190766 [(6,t190767),(8,t190768)])
theorem t165672_ok : checkTreeNode 12 85 13 [1,7,10,11,9,3,0,5,0,2,4] [] [] t165672 = true := by
  dsimp only [t165672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190766_ok,t190767_ok,t190768_ok]
  decide +kernel
def t165671 : CertTree := (.conflictDup 5 8 8 11)
theorem t165671_ok : checkTreeNode 12 85 13 [1,7,0,9,11,3,10,5,12,2,4] [] [] t165671 = true := by
  decide +kernel
def t165670 : CertTree := (.conflictDup 0 4 4 8)
theorem t165670_ok : checkTreeNode 12 85 13 [1,7,12,9,11,3,10,5,0,2,4] [] [] t165670 = true := by
  decide +kernel
def t165669 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165669_ok : checkTreeNode 12 85 13 [1,7,0,9,11,3,10,5,0,2,4] [12] [] t165669 = true := by
  decide +kernel
def t165668 : CertTree := (.conflictDup 0 3 8 11)
theorem t165668_ok : checkTreeNode 12 85 13 [1,7,10,9,11,3,0,5,12,2,4] [] [] t165668 = true := by
  decide +kernel
def t165667 : CertTree := (.conflictDup 1 3 6 8)
theorem t165667_ok : checkTreeNode 12 85 13 [1,7,10,9,11,3,12,5,0,2,4] [] [] t165667 = true := by
  decide +kernel
def t165666 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165666_ok : checkTreeNode 12 85 13 [1,7,10,9,11,3,0,5,0,2,4] [12] [] t165666 = true := by
  decide +kernel
def t165665 : CertTree := (.conflictDup 5 8 8 11)
theorem t165665_ok : checkTreeNode 12 85 13 [1,7,9,0,11,3,10,5,12,2,4] [] [] t165665 = true := by
  decide +kernel
def t165664 : CertTree := (.conflictDup 0 4 4 8)
theorem t165664_ok : checkTreeNode 12 85 13 [1,7,9,12,11,3,10,5,0,2,4] [] [] t165664 = true := by
  decide +kernel
def t165663 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t165663_ok : checkTreeNode 12 85 13 [1,7,9,0,11,3,10,5,0,2,4] [12] [] t165663 = true := by
  decide +kernel
def t165662 : CertTree := (.conflictDup 5 8 8 11)
theorem t165662_ok : checkTreeNode 12 85 13 [1,7,9,11,0,3,10,5,12,2,4] [] [] t165662 = true := by
  decide +kernel
def t165661 : CertTree := (.conflictDup 4 6 6 8)
theorem t165661_ok : checkTreeNode 12 85 13 [1,7,9,11,12,3,10,5,0,2,4] [] [] t165661 = true := by
  decide +kernel
def t165660 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t165660_ok : checkTreeNode 12 85 13 [1,7,9,11,0,3,10,5,0,2,4] [12] [] t165660 = true := by
  decide +kernel
def t165659 : CertTree := (.conflictDup 0 3 7 9)
theorem t165659_ok : checkTreeNode 12 85 13 [1,7,9,11,10,3,0,5,12,2,4] [] [] t165659 = true := by
  decide +kernel
def t165658 : CertTree := (.conflictDup 0 3 6 8)
theorem t165658_ok : checkTreeNode 12 85 13 [1,7,9,11,10,3,12,5,0,2,4] [] [] t165658 = true := by
  decide +kernel
def t165657 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165657_ok : checkTreeNode 12 85 13 [1,7,9,11,10,3,0,5,0,2,4] [12] [] t165657 = true := by
  decide +kernel
def t165656 : CertTree := (.conflictDup 4 6 8 10)
theorem t165656_ok : checkTreeNode 12 85 13 [1,7,9,10,11,3,0,5,12,2,4] [] [] t165656 = true := by
  decide +kernel
def t165655 : CertTree := (.conflictDup 0 3 6 8)
theorem t165655_ok : checkTreeNode 12 85 13 [1,7,9,10,11,3,12,5,0,2,4] [] [] t165655 = true := by
  decide +kernel
def t165654 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165654_ok : checkTreeNode 12 85 13 [1,7,9,10,11,3,0,5,0,2,4] [12] [] t165654 = true := by
  decide +kernel
def t129254 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24318818c2)] [])
theorem t129254_ok : checkTreeNode 12 85 12 [1,8,0,0,7,3,0,5,11,2,4] [] [] t129254 = true := by
  decide +kernel
def t129253 : CertTree := (.dual 9999 [(526,p 0x5cb4a05a4e2d261492913c618830c2),(527,p 0xb94940d24318818c2)] [])
theorem t129253_ok : checkTreeNode 12 85 12 [1,8,0,0,7,3,11,5,0,2,4] [] [] t129253 = true := by
  decide +kernel
def t129252 : CertTree := (.branch false t165699 [(2,t165700),(6,t165701),(8,t165702)])
theorem t129252_ok : checkTreeNode 12 85 12 [1,8,0,11,7,3,0,5,0,2,4] [] [] t129252 = true := by
  dsimp only [t129252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165699_ok,t165700_ok,t165701_ok,t165702_ok]
  decide +kernel
def t129251 : CertTree := (.branch false t165695 [(3,t165696),(6,t165697),(8,t165698)])
theorem t129251_ok : checkTreeNode 12 85 12 [1,8,11,0,7,3,0,5,0,2,4] [] [] t129251 = true := by
  dsimp only [t129251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165695_ok,t165696_ok,t165697_ok,t165698_ok]
  decide +kernel
def t129250 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t129250_ok : checkTreeNode 12 85 12 [1,8,0,0,7,3,0,5,0,2,4] [11] [] t129250 = true := by
  decide +kernel
def t129249 : CertTree := (.branch false t165691 [(2,t165692),(6,t165693),(8,t165694)])
theorem t129249_ok : checkTreeNode 12 85 12 [1,9,0,7,8,3,0,5,0,2,4] [] [] t129249 = true := by
  dsimp only [t129249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165691_ok,t165692_ok,t165693_ok,t165694_ok]
  decide +kernel
def t129248 : CertTree := (.advance 5 7 t165690)
theorem t129248_ok : checkTreeNode 12 85 12 [1,10,8,7,0,3,9,5,0,2,4] [] [] t129248 = true := by
  dsimp only [t129248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165690_ok]
  decide +kernel
def t129247 : CertTree := (.conflictDup 1 3 8 11)
theorem t129247_ok : checkTreeNode 12 85 12 [1,9,8,7,0,3,0,5,11,2,4] [] [] t129247 = true := by
  decide +kernel
def t129246 : CertTree := (.branch false t165687 [(4,t165688),(8,t165689)])
theorem t129246_ok : checkTreeNode 12 85 12 [1,9,8,7,0,3,11,5,0,2,4] [] [] t129246 = true := by
  dsimp only [t129246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165687_ok,t165688_ok,t165689_ok]
  decide +kernel
def t129245 : CertTree := (.conflictDup 0 3 3 5)
theorem t129245_ok : checkTreeNode 12 85 12 [1,9,8,7,11,3,0,5,0,2,4] [] [] t129245 = true := by
  decide +kernel
def t129244 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129244_ok : checkTreeNode 12 85 12 [1,9,8,7,0,3,0,5,0,2,4] [11] [] t129244 = true := by
  decide +kernel
def t129243 : CertTree := (.conflictDup 5 7 8 10)
theorem t129243_ok : checkTreeNode 12 85 12 [1,8,0,7,0,3,10,5,11,2,4] [] [] t129243 = true := by
  decide +kernel
def t129242 : CertTree := (.conflictDup 3 5 5 8)
theorem t129242_ok : checkTreeNode 12 85 12 [1,8,0,7,11,3,10,5,0,2,4] [] [] t129242 = true := by
  decide +kernel
def t129241 : CertTree := (.conflictDup 2 4 5 8)
theorem t129241_ok : checkTreeNode 12 85 12 [1,8,11,7,0,3,10,5,0,2,4] [] [] t129241 = true := by
  decide +kernel
def t129240 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t129240_ok : checkTreeNode 12 85 12 [1,8,0,7,0,3,10,5,0,2,4] [11] [] t129240 = true := by
  decide +kernel
def t129239 : CertTree := (.conflictDup 3 5 8 11)
theorem t129239_ok : checkTreeNode 12 85 12 [1,8,0,7,10,3,0,5,11,2,4] [] [] t129239 = true := by
  decide +kernel
def t129238 : CertTree := (.dual 23 [(1,p 0xb96940b49c5a4c3c618830c2),(1,p 0xb96940b49c524c34518828c2)] [])
theorem t129238_ok : checkTreeNode 12 85 12 [1,8,0,7,10,3,11,5,0,2,4] [] [] t129238 = true := by
  decide +kernel
def t129237 : CertTree := (.conflictDup 0 3 3 6)
theorem t129237_ok : checkTreeNode 12 85 12 [1,8,11,7,10,3,0,5,0,2,4] [] [] t129237 = true := by
  decide +kernel
def t129236 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129236_ok : checkTreeNode 12 85 12 [1,8,0,7,10,3,0,5,0,2,4] [11] [] t129236 = true := by
  decide +kernel
def t129235 : CertTree := (.conflictDup 2 4 8 11)
theorem t129235_ok : checkTreeNode 12 85 12 [1,8,10,7,0,3,0,5,11,2,4] [] [] t129235 = true := by
  decide +kernel
def t129234 : CertTree := (.conflictDup 0 3 5 8)
theorem t129234_ok : checkTreeNode 12 85 12 [1,8,10,7,0,3,11,5,0,2,4] [] [] t129234 = true := by
  decide +kernel
def t129233 : CertTree := (.conflictDup 1 3 3 5)
theorem t129233_ok : checkTreeNode 12 85 12 [1,8,10,7,11,3,0,5,0,2,4] [] [] t129233 = true := by
  decide +kernel
def t129232 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129232_ok : checkTreeNode 12 85 12 [1,8,10,7,0,3,0,5,0,2,4] [11] [] t129232 = true := by
  decide +kernel
def t129231 : CertTree := (.branch false t165683 [(3,t165684),(6,t165685),(8,t165686)])
theorem t129231_ok : checkTreeNode 12 85 12 [1,9,7,0,8,3,0,5,0,2,4] [] [] t129231 = true := by
  dsimp only [t129231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165683_ok,t165684_ok,t165685_ok,t165686_ok]
  decide +kernel
def t129230 : CertTree := (.conflictDup 0 3 8 11)
theorem t129230_ok : checkTreeNode 12 85 12 [1,9,7,8,0,3,0,5,11,2,4] [] [] t129230 = true := by
  decide +kernel
def t129229 : CertTree := (.conflictDup 1 3 6 8)
theorem t129229_ok : checkTreeNode 12 85 12 [1,9,7,8,0,3,11,5,0,2,4] [] [] t129229 = true := by
  decide +kernel
def t129228 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t129228_ok : checkTreeNode 12 85 12 [1,9,7,8,11,3,0,5,0,2,4] [] [] t129228 = true := by
  decide +kernel
def t129227 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129227_ok : checkTreeNode 12 85 12 [1,9,7,8,0,3,0,5,0,2,4] [11] [] t129227 = true := by
  decide +kernel
def t129226 : CertTree := (.conflictDup 4 6 8 10)
theorem t129226_ok : checkTreeNode 12 85 12 [1,8,7,0,10,3,0,5,11,2,4] [] [] t129226 = true := by
  decide +kernel
def t129225 : CertTree := (.conflictDup 0 3 6 8)
theorem t129225_ok : checkTreeNode 12 85 12 [1,8,7,0,10,3,11,5,0,2,4] [] [] t129225 = true := by
  decide +kernel
def t129224 : CertTree := (.branch false t165680 [(6,t165681),(8,t165682)])
theorem t129224_ok : checkTreeNode 12 85 12 [1,8,7,11,10,3,0,5,0,2,4] [] [] t129224 = true := by
  dsimp only [t129224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165680_ok,t165681_ok,t165682_ok]
  decide +kernel
def t129223 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129223_ok : checkTreeNode 12 85 12 [1,8,7,0,10,3,0,5,0,2,4] [11] [] t129223 = true := by
  decide +kernel
def t129222 : CertTree := (.conflictDup 2 4 8 11)
theorem t129222_ok : checkTreeNode 12 85 12 [1,8,7,10,0,3,0,5,11,2,4] [] [] t129222 = true := by
  decide +kernel
def t129221 : CertTree := (.conflictDup 0 3 6 8)
theorem t129221_ok : checkTreeNode 12 85 12 [1,8,7,10,0,3,11,5,0,2,4] [] [] t129221 = true := by
  decide +kernel
def t129220 : CertTree := (.branch false t165677 [(6,t165678),(8,t165679)])
theorem t129220_ok : checkTreeNode 12 85 12 [1,8,7,10,11,3,0,5,0,2,4] [] [] t129220 = true := by
  dsimp only [t129220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165677_ok,t165678_ok,t165679_ok]
  decide +kernel
def t129219 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129219_ok : checkTreeNode 12 85 12 [1,8,7,10,0,3,0,5,0,2,4] [11] [] t129219 = true := by
  decide +kernel
def t129218 : CertTree := (.conflictDup 5 8 8 11)
theorem t129218_ok : checkTreeNode 12 85 12 [1,7,0,0,10,3,9,5,11,2,4] [] [] t129218 = true := by
  decide +kernel
def t129217 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c34418820c2),(3334,p 0x18c6)] [])
theorem t129217_ok : checkTreeNode 12 85 12 [1,7,0,11,10,3,9,5,0,2,4] [] [] t129217 = true := by
  decide +kernel
def t129216 : CertTree := (.advance 5 7 t165676)
theorem t129216_ok : checkTreeNode 12 85 12 [1,7,11,0,10,3,9,5,0,2,4] [] [] t129216 = true := by
  dsimp only [t129216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165676_ok]
  decide +kernel
def t129215 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t129215_ok : checkTreeNode 12 85 12 [1,7,0,0,10,3,9,5,0,2,4] [11] [] t129215 = true := by
  decide +kernel
def t129214 : CertTree := (.conflictDup 5 8 8 11)
theorem t129214_ok : checkTreeNode 12 85 12 [1,7,0,10,0,3,9,5,11,2,4] [] [] t129214 = true := by
  decide +kernel
def t129213 : CertTree := (.conflictDup 4 6 6 8)
theorem t129213_ok : checkTreeNode 12 85 12 [1,7,0,10,11,3,9,5,0,2,4] [] [] t129213 = true := by
  decide +kernel
def t129212 : CertTree := (.advance 5 7 t165675)
theorem t129212_ok : checkTreeNode 12 85 12 [1,7,11,10,0,3,9,5,0,2,4] [] [] t129212 = true := by
  dsimp only [t129212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165675_ok]
  decide +kernel
def t129211 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t129211_ok : checkTreeNode 12 85 12 [1,7,0,10,0,3,9,5,0,2,4] [11] [] t129211 = true := by
  decide +kernel
def t129210 : CertTree := (.conflictDup 5 7 8 10)
theorem t129210_ok : checkTreeNode 12 85 12 [1,7,0,0,9,3,10,5,11,2,4] [] [] t129210 = true := by
  decide +kernel
def t129209 : CertTree := (.advance 4 6 t165674)
theorem t129209_ok : checkTreeNode 12 85 12 [1,7,0,11,9,3,10,5,0,2,4] [] [] t129209 = true := by
  dsimp only [t129209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165674_ok]
  decide +kernel
def t129208 : CertTree := (.conflictDup 1 3 5 8)
theorem t129208_ok : checkTreeNode 12 85 12 [1,7,11,0,9,3,10,5,0,2,4] [] [] t129208 = true := by
  decide +kernel
def t129207 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t129207_ok : checkTreeNode 12 85 12 [1,7,0,0,9,3,10,5,0,2,4] [11] [] t129207 = true := by
  decide +kernel
def t129206 : CertTree := (.conflictDup 3 6 7 11)
theorem t129206_ok : checkTreeNode 12 85 12 [1,7,0,10,9,3,0,5,11,2,4] [] [] t129206 = true := by
  decide +kernel
def t129205 : CertTree := (.conflictDup 3 5 5 8)
theorem t129205_ok : checkTreeNode 12 85 12 [1,7,0,10,9,3,11,5,0,2,4] [] [] t129205 = true := by
  decide +kernel
def t129204 : CertTree := (.conflictDup 0 3 3 5)
theorem t129204_ok : checkTreeNode 12 85 12 [1,7,11,10,9,3,0,5,0,2,4] [] [] t129204 = true := by
  decide +kernel
def t129203 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129203_ok : checkTreeNode 12 85 12 [1,7,0,10,9,3,0,5,0,2,4] [11] [] t129203 = true := by
  decide +kernel
def t129202 : CertTree := (.conflictDup 1 3 8 11)
theorem t129202_ok : checkTreeNode 12 85 12 [1,7,10,0,9,3,0,5,11,2,4] [] [] t129202 = true := by
  decide +kernel
def t129201 : CertTree := (.advance 4 6 t165673)
theorem t129201_ok : checkTreeNode 12 85 12 [1,7,10,0,9,3,11,5,0,2,4] [] [] t129201 = true := by
  dsimp only [t129201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165673_ok]
  decide +kernel
def t129200 : CertTree := (.advance 4 6 t165672)
theorem t129200_ok : checkTreeNode 12 85 12 [1,7,10,11,9,3,0,5,0,2,4] [] [] t129200 = true := by
  dsimp only [t129200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165672_ok]
  decide +kernel
def t129199 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129199_ok : checkTreeNode 12 85 12 [1,7,10,0,9,3,0,5,0,2,4] [11] [] t129199 = true := by
  decide +kernel
def t129198 : CertTree := (.conflictDup 5 7 8 10)
theorem t129198_ok : checkTreeNode 12 85 12 [1,7,0,9,0,3,10,5,11,2,4] [] [] t129198 = true := by
  decide +kernel
def t129197 : CertTree := (.branch false t165669 [(2,t165670),(8,t165671)])
theorem t129197_ok : checkTreeNode 12 85 12 [1,7,0,9,11,3,10,5,0,2,4] [] [] t129197 = true := by
  dsimp only [t129197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165669_ok,t165670_ok,t165671_ok]
  decide +kernel
def t129196 : CertTree := (.conflictDup 1 3 5 8)
theorem t129196_ok : checkTreeNode 12 85 12 [1,7,11,9,0,3,10,5,0,2,4] [] [] t129196 = true := by
  decide +kernel
def t129195 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t129195_ok : checkTreeNode 12 85 12 [1,7,0,9,0,3,10,5,0,2,4] [11] [] t129195 = true := by
  decide +kernel
def t129194 : CertTree := (.conflictDup 4 6 8 10)
theorem t129194_ok : checkTreeNode 12 85 12 [1,7,0,9,10,3,0,5,11,2,4] [] [] t129194 = true := by
  decide +kernel
def t129193 : CertTree := (.conflictDup 3 5 5 8)
theorem t129193_ok : checkTreeNode 12 85 12 [1,7,0,9,10,3,11,5,0,2,4] [] [] t129193 = true := by
  decide +kernel
def t129192 : CertTree := (.conflictDup 0 3 3 5)
theorem t129192_ok : checkTreeNode 12 85 12 [1,7,11,9,10,3,0,5,0,2,4] [] [] t129192 = true := by
  decide +kernel
def t129191 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129191_ok : checkTreeNode 12 85 12 [1,7,0,9,10,3,0,5,0,2,4] [11] [] t129191 = true := by
  decide +kernel
def t129190 : CertTree := (.conflictDup 1 3 8 11)
theorem t129190_ok : checkTreeNode 12 85 12 [1,7,10,9,0,3,0,5,11,2,4] [] [] t129190 = true := by
  decide +kernel
def t129189 : CertTree := (.conflictDup 2 4 5 8)
theorem t129189_ok : checkTreeNode 12 85 12 [1,7,10,9,0,3,11,5,0,2,4] [] [] t129189 = true := by
  decide +kernel
def t129188 : CertTree := (.branch false t165666 [(6,t165667),(8,t165668)])
theorem t129188_ok : checkTreeNode 12 85 12 [1,7,10,9,11,3,0,5,0,2,4] [] [] t129188 = true := by
  dsimp only [t129188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165666_ok,t165667_ok,t165668_ok]
  decide +kernel
def t129187 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129187_ok : checkTreeNode 12 85 12 [1,7,10,9,0,3,0,5,0,2,4] [11] [] t129187 = true := by
  decide +kernel
def t129186 : CertTree := (.conflictDup 0 3 8 11)
theorem t129186_ok : checkTreeNode 12 85 12 [1,7,9,0,0,3,10,5,11,2,4] [] [] t129186 = true := by
  decide +kernel
def t129185 : CertTree := (.branch false t165663 [(3,t165664),(8,t165665)])
theorem t129185_ok : checkTreeNode 12 85 12 [1,7,9,0,11,3,10,5,0,2,4] [] [] t129185 = true := by
  dsimp only [t129185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165663_ok,t165664_ok,t165665_ok]
  decide +kernel
def t129184 : CertTree := (.branch false t165660 [(4,t165661),(8,t165662)])
theorem t129184_ok : checkTreeNode 12 85 12 [1,7,9,11,0,3,10,5,0,2,4] [] [] t129184 = true := by
  dsimp only [t129184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165660_ok,t165661_ok,t165662_ok]
  decide +kernel
def t129183 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t129183_ok : checkTreeNode 12 85 12 [1,7,9,0,0,3,10,5,0,2,4] [11] [] t129183 = true := by
  decide +kernel
def t129182 : CertTree := (.conflictDup 0 3 8 11)
theorem t129182_ok : checkTreeNode 12 85 12 [1,7,9,0,10,3,0,5,11,2,4] [] [] t129182 = true := by
  decide +kernel
def t129181 : CertTree := (.conflictDup 1 3 6 8)
theorem t129181_ok : checkTreeNode 12 85 12 [1,7,9,0,10,3,11,5,0,2,4] [] [] t129181 = true := by
  decide +kernel
def t129180 : CertTree := (.branch false t165657 [(6,t165658),(8,t165659)])
theorem t129180_ok : checkTreeNode 12 85 12 [1,7,9,11,10,3,0,5,0,2,4] [] [] t129180 = true := by
  dsimp only [t129180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165657_ok,t165658_ok,t165659_ok]
  decide +kernel
def t129179 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129179_ok : checkTreeNode 12 85 12 [1,7,9,0,10,3,0,5,0,2,4] [11] [] t129179 = true := by
  decide +kernel
def t129178 : CertTree := (.conflictDup 0 3 8 11)
theorem t129178_ok : checkTreeNode 12 85 12 [1,7,9,10,0,3,0,5,11,2,4] [] [] t129178 = true := by
  decide +kernel
def t129177 : CertTree := (.conflictDup 1 3 6 8)
theorem t129177_ok : checkTreeNode 12 85 12 [1,7,9,10,0,3,11,5,0,2,4] [] [] t129177 = true := by
  decide +kernel
def t129176 : CertTree := (.branch false t165654 [(6,t165655),(8,t165656)])
theorem t129176_ok : checkTreeNode 12 85 12 [1,7,9,10,11,3,0,5,0,2,4] [] [] t129176 = true := by
  dsimp only [t129176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165654_ok,t165655_ok,t165656_ok]
  decide +kernel
def t129175 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129175_ok : checkTreeNode 12 85 12 [1,7,9,10,0,3,0,5,0,2,4] [11] [] t129175 = true := by
  decide +kernel
def t91734 : CertTree := (.branch false t129250 [(2,t129251),(3,t129252),(6,t129253),(8,t129254)])
theorem t91734_ok : checkTreeNode 12 85 11 [1,8,0,0,7,3,0,5,0,2,4] [] [] t91734 = true := by
  dsimp only [t91734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129250_ok,t129251_ok,t129252_ok,t129253_ok,t129254_ok]
  decide +kernel
def t91733 : CertTree := (.advance 4 6 t129249)
theorem t91733_ok : checkTreeNode 12 85 11 [1,9,0,7,8,3,0,5,0,2,4] [] [] t91733 = true := by
  dsimp only [t91733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129249_ok]
  decide +kernel
def t91732 : CertTree := (.conflictDup 5 7 8 10)
theorem t91732_ok : checkTreeNode 12 85 11 [1,0,8,7,0,3,9,5,10,2,4] [] [] t91732 = true := by
  decide +kernel
def t91731 : CertTree := (.conflictDup 3 5 5 8)
theorem t91731_ok : checkTreeNode 12 85 11 [1,0,8,7,10,3,9,5,0,2,4] [] [] t91731 = true := by
  decide +kernel
def t91730 : CertTree := (.advance 0 2 t129248)
theorem t91730_ok : checkTreeNode 12 85 11 [1,10,8,7,0,3,9,5,0,2,4] [] [] t91730 = true := by
  dsimp only [t91730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129248_ok]
  decide +kernel
def t91729 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t91729_ok : checkTreeNode 12 85 11 [1,0,8,7,0,3,9,5,0,2,4] [10] [] t91729 = true := by
  decide +kernel
def t91728 : CertTree := (.branch false t129244 [(4,t129245),(6,t129246),(8,t129247)])
theorem t91728_ok : checkTreeNode 12 85 11 [1,9,8,7,0,3,0,5,0,2,4] [] [] t91728 = true := by
  dsimp only [t91728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129244_ok,t129245_ok,t129246_ok,t129247_ok]
  decide +kernel
def t91727 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t91727_ok : checkTreeNode 12 85 11 [1,8,0,7,0,3,0,5,10,2,4] [] [] t91727 = true := by
  decide +kernel
def t91726 : CertTree := (.branch false t129240 [(2,t129241),(4,t129242),(8,t129243)])
theorem t91726_ok : checkTreeNode 12 85 11 [1,8,0,7,0,3,10,5,0,2,4] [] [] t91726 = true := by
  dsimp only [t91726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129240_ok,t129241_ok,t129242_ok,t129243_ok]
  decide +kernel
def t91725 : CertTree := (.branch false t129236 [(2,t129237),(6,t129238),(8,t129239)])
theorem t91725_ok : checkTreeNode 12 85 11 [1,8,0,7,10,3,0,5,0,2,4] [] [] t91725 = true := by
  dsimp only [t91725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129236_ok,t129237_ok,t129238_ok,t129239_ok]
  decide +kernel
def t91724 : CertTree := (.branch false t129232 [(4,t129233),(6,t129234),(8,t129235)])
theorem t91724_ok : checkTreeNode 12 85 11 [1,8,10,7,0,3,0,5,0,2,4] [] [] t91724 = true := by
  dsimp only [t91724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129232_ok,t129233_ok,t129234_ok,t129235_ok]
  decide +kernel
def t91723 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t91723_ok : checkTreeNode 12 85 11 [1,8,0,7,0,3,0,5,0,2,4] [10] [] t91723 = true := by
  decide +kernel
def t91722 : CertTree := (.advance 4 6 t129231)
theorem t91722_ok : checkTreeNode 12 85 11 [1,9,7,0,8,3,0,5,0,2,4] [] [] t91722 = true := by
  dsimp only [t91722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129231_ok]
  decide +kernel
def t91721 : CertTree := (.conflictDup 5 7 8 10)
theorem t91721_ok : checkTreeNode 12 85 11 [1,0,7,8,0,3,9,5,10,2,4] [] [] t91721 = true := by
  decide +kernel
def t91720 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t91720_ok : checkTreeNode 12 85 11 [1,0,7,8,10,3,9,5,0,2,4] [] [] t91720 = true := by
  decide +kernel
def t91719 : CertTree := (.conflictDup 1 3 5 8)
theorem t91719_ok : checkTreeNode 12 85 11 [1,10,7,8,0,3,9,5,0,2,4] [] [] t91719 = true := by
  decide +kernel
def t91718 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t91718_ok : checkTreeNode 12 85 11 [1,0,7,8,0,3,9,5,0,2,4] [10] [] t91718 = true := by
  decide +kernel
def t91717 : CertTree := (.branch false t129227 [(4,t129228),(6,t129229),(8,t129230)])
theorem t91717_ok : checkTreeNode 12 85 11 [1,9,7,8,0,3,0,5,0,2,4] [] [] t91717 = true := by
  dsimp only [t91717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129227_ok,t129228_ok,t129229_ok,t129230_ok]
  decide +kernel
def t91716 : CertTree := (.conflictDup 0 3 8 11)
theorem t91716_ok : checkTreeNode 12 85 11 [1,8,7,0,0,3,0,5,10,2,4] [] [] t91716 = true := by
  decide +kernel
def t91715 : CertTree := (.conflictDup 1 3 6 8)
theorem t91715_ok : checkTreeNode 12 85 11 [1,8,7,0,0,3,10,5,0,2,4] [] [] t91715 = true := by
  decide +kernel
def t91714 : CertTree := (.branch false t129223 [(3,t129224),(6,t129225),(8,t129226)])
theorem t91714_ok : checkTreeNode 12 85 11 [1,8,7,0,10,3,0,5,0,2,4] [] [] t91714 = true := by
  dsimp only [t91714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129223_ok,t129224_ok,t129225_ok,t129226_ok]
  decide +kernel
def t91713 : CertTree := (.branch false t129219 [(4,t129220),(6,t129221),(8,t129222)])
theorem t91713_ok : checkTreeNode 12 85 11 [1,8,7,10,0,3,0,5,0,2,4] [] [] t91713 = true := by
  dsimp only [t91713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129219_ok,t129220_ok,t129221_ok,t129222_ok]
  decide +kernel
def t91712 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t91712_ok : checkTreeNode 12 85 11 [1,8,7,0,0,3,0,5,0,2,4] [10] [] t91712 = true := by
  decide +kernel
def t91711 : CertTree := (.conflictDup 5 7 8 10)
theorem t91711_ok : checkTreeNode 12 85 11 [1,7,0,0,0,3,9,5,10,2,4] [] [] t91711 = true := by
  decide +kernel
def t91710 : CertTree := (.branch false t129215 [(2,t129216),(3,t129217),(8,t129218)])
theorem t91710_ok : checkTreeNode 12 85 11 [1,7,0,0,10,3,9,5,0,2,4] [] [] t91710 = true := by
  dsimp only [t91710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129215_ok,t129216_ok,t129217_ok,t129218_ok]
  decide +kernel
def t91709 : CertTree := (.branch false t129211 [(2,t129212),(4,t129213),(8,t129214)])
theorem t91709_ok : checkTreeNode 12 85 11 [1,7,0,10,0,3,9,5,0,2,4] [] [] t91709 = true := by
  dsimp only [t91709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129211_ok,t129212_ok,t129213_ok,t129214_ok]
  decide +kernel
def t91708 : CertTree := (.conflictDup 1 3 5 8)
theorem t91708_ok : checkTreeNode 12 85 11 [1,7,10,0,0,3,9,5,0,2,4] [] [] t91708 = true := by
  decide +kernel
def t91707 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t91707_ok : checkTreeNode 12 85 11 [1,7,0,0,0,3,9,5,0,2,4] [10] [] t91707 = true := by
  decide +kernel
def t91706 : CertTree := (.conflictDup 4 6 8 10)
theorem t91706_ok : checkTreeNode 12 85 11 [1,7,0,0,9,3,0,5,10,2,4] [] [] t91706 = true := by
  decide +kernel
def t91705 : CertTree := (.branch false t129207 [(2,t129208),(3,t129209),(8,t129210)])
theorem t91705_ok : checkTreeNode 12 85 11 [1,7,0,0,9,3,10,5,0,2,4] [] [] t91705 = true := by
  dsimp only [t91705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129207_ok,t129208_ok,t129209_ok,t129210_ok]
  decide +kernel
def t91704 : CertTree := (.branch false t129203 [(2,t129204),(6,t129205),(8,t129206)])
theorem t91704_ok : checkTreeNode 12 85 11 [1,7,0,10,9,3,0,5,0,2,4] [] [] t91704 = true := by
  dsimp only [t91704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129203_ok,t129204_ok,t129205_ok,t129206_ok]
  decide +kernel
def t91703 : CertTree := (.branch false t129199 [(3,t129200),(6,t129201),(8,t129202)])
theorem t91703_ok : checkTreeNode 12 85 11 [1,7,10,0,9,3,0,5,0,2,4] [] [] t91703 = true := by
  dsimp only [t91703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129199_ok,t129200_ok,t129201_ok,t129202_ok]
  decide +kernel
def t91702 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t91702_ok : checkTreeNode 12 85 11 [1,7,0,0,9,3,0,5,0,2,4] [10] [] t91702 = true := by
  decide +kernel
def t91701 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t91701_ok : checkTreeNode 12 85 11 [1,7,0,9,0,3,0,5,10,2,4] [] [] t91701 = true := by
  decide +kernel
def t91700 : CertTree := (.branch false t129195 [(2,t129196),(4,t129197),(8,t129198)])
theorem t91700_ok : checkTreeNode 12 85 11 [1,7,0,9,0,3,10,5,0,2,4] [] [] t91700 = true := by
  dsimp only [t91700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129195_ok,t129196_ok,t129197_ok,t129198_ok]
  decide +kernel
def t91699 : CertTree := (.branch false t129191 [(2,t129192),(6,t129193),(8,t129194)])
theorem t91699_ok : checkTreeNode 12 85 11 [1,7,0,9,10,3,0,5,0,2,4] [] [] t91699 = true := by
  dsimp only [t91699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129191_ok,t129192_ok,t129193_ok,t129194_ok]
  decide +kernel
def t91698 : CertTree := (.branch false t129187 [(4,t129188),(6,t129189),(8,t129190)])
theorem t91698_ok : checkTreeNode 12 85 11 [1,7,10,9,0,3,0,5,0,2,4] [] [] t91698 = true := by
  dsimp only [t91698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129187_ok,t129188_ok,t129189_ok,t129190_ok]
  decide +kernel
def t91697 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t91697_ok : checkTreeNode 12 85 11 [1,7,0,9,0,3,0,5,0,2,4] [10] [] t91697 = true := by
  decide +kernel
def t91696 : CertTree := (.conflictDup 1 3 8 11)
theorem t91696_ok : checkTreeNode 12 85 11 [1,7,9,0,0,3,0,5,10,2,4] [] [] t91696 = true := by
  decide +kernel
def t91695 : CertTree := (.branch false t129183 [(3,t129184),(4,t129185),(8,t129186)])
theorem t91695_ok : checkTreeNode 12 85 11 [1,7,9,0,0,3,10,5,0,2,4] [] [] t91695 = true := by
  dsimp only [t91695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129183_ok,t129184_ok,t129185_ok,t129186_ok]
  decide +kernel
def t91694 : CertTree := (.branch false t129179 [(3,t129180),(6,t129181),(8,t129182)])
theorem t91694_ok : checkTreeNode 12 85 11 [1,7,9,0,10,3,0,5,0,2,4] [] [] t91694 = true := by
  dsimp only [t91694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129179_ok,t129180_ok,t129181_ok,t129182_ok]
  decide +kernel
def t91693 : CertTree := (.branch false t129175 [(4,t129176),(6,t129177),(8,t129178)])
theorem t91693_ok : checkTreeNode 12 85 11 [1,7,9,10,0,3,0,5,0,2,4] [] [] t91693 = true := by
  dsimp only [t91693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129175_ok,t129176_ok,t129177_ok,t129178_ok]
  decide +kernel
def t91692 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t91692_ok : checkTreeNode 12 85 11 [1,7,9,0,0,3,0,5,0,2,4] [10] [] t91692 = true := by
  decide +kernel
def t55318 : CertTree := (.conflictDup 3 5 8 11)
theorem t55318_ok : checkTreeNode 12 85 10 [1,0,0,8,7,3,0,5,9,2,4] [] [] t55318 = true := by
  decide +kernel
def t55317 : CertTree := (.dual 48 [(2,p 0x172d281693894986962882),(1,p 0xb96940949c5922082),(2,p 0x5cb4a04922082),(3,p 0xb4a438e1882),(1,p 0xa1082)] [])
theorem t55317_ok : checkTreeNode 12 85 10 [1,0,0,8,7,3,9,5,0,2,4] [] [] t55317 = true := by
  decide +kernel
def t55316 : CertTree := (.dual 80 [(1,p 0x5cb4a0b96730a39441c81ce31a3082),(4,p 0x2e5a5044839841ca1ce4122082),(7,p 0x172d282241cc1ce50e1882)] [])
theorem t55316_ok : checkTreeNode 12 85 10 [1,0,9,8,7,3,0,5,0,2,4] [] [] t55316 = true := by
  decide +kernel
def t55315 : CertTree := (.conflictDup 0 2 4 6)
theorem t55315_ok : checkTreeNode 12 85 10 [1,9,0,8,7,3,0,5,0,2,4] [] [] t55315 = true := by
  decide +kernel
def t55314 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t55314_ok : checkTreeNode 12 85 10 [1,0,0,8,7,3,0,5,0,2,4] [9] [] t55314 = true := by
  decide +kernel
def t55313 : CertTree := (.dual 10001 [(1667,p 0x1120e60e728d10830e1882),(833,p 0x1e39cc18840a1082),(833,p 0x10840a1082)] [])
theorem t55313_ok : checkTreeNode 12 85 10 [1,0,8,0,7,3,0,5,9,2,4] [] [] t55313 = true := by
  decide +kernel
def t55312 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb94940d10830e1882),(2,p 0xa1082)] [])
theorem t55312_ok : checkTreeNode 12 85 10 [1,0,8,0,7,3,9,5,0,2,4] [] [] t55312 = true := by
  decide +kernel
def t55311 : CertTree := (.dual 80 [(1,p 0x5cb4a0b96730a39441c81ce31a3082),(4,p 0x2e5a5044839841ca1ce4122082),(7,p 0x172d282241cc1ce50e1882)] [])
theorem t55311_ok : checkTreeNode 12 85 10 [1,0,8,9,7,3,0,5,0,2,4] [] [] t55311 = true := by
  decide +kernel
def t55310 : CertTree := (.conflictDup 0 2 4 6)
theorem t55310_ok : checkTreeNode 12 85 10 [1,9,8,0,7,3,0,5,0,2,4] [] [] t55310 = true := by
  decide +kernel
def t55309 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55309_ok : checkTreeNode 12 85 10 [1,0,8,0,7,3,0,5,0,2,4] [9] [] t55309 = true := by
  decide +kernel
def t55308 : CertTree := (.advance 4 6 t91734)
theorem t55308_ok : checkTreeNode 12 85 10 [1,8,0,0,7,3,0,5,0,2,4] [] [] t55308 = true := by
  dsimp only [t55308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91734_ok]
  decide +kernel
def t55307 : CertTree := (.conflictDup 3 5 8 11)
theorem t55307_ok : checkTreeNode 12 85 10 [1,0,0,7,8,3,0,5,9,2,4] [] [] t55307 = true := by
  decide +kernel
def t55306 : CertTree := (.dual 48 [(2,p 0x172d281693894986962882),(1,p 0xb96940949c5922082),(2,p 0x5cb4a04922082),(3,p 0xb4a438e1882),(1,p 0xa1082)] [])
theorem t55306_ok : checkTreeNode 12 85 10 [1,0,0,7,8,3,9,5,0,2,4] [] [] t55306 = true := by
  decide +kernel
def t55305 : CertTree := (.dual 80 [(1,p 0x5cb4a0b96730a39441c81ce31a3082),(4,p 0x2e5a5044839841ca1ce4122082),(7,p 0x172d282241cc1ce50e1882)] [])
theorem t55305_ok : checkTreeNode 12 85 10 [1,0,9,7,8,3,0,5,0,2,4] [] [] t55305 = true := by
  decide +kernel
def t55304 : CertTree := (.advance 0 2 t91733)
theorem t55304_ok : checkTreeNode 12 85 10 [1,9,0,7,8,3,0,5,0,2,4] [] [] t55304 = true := by
  dsimp only [t55304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91733_ok]
  decide +kernel
def t55303 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t55303_ok : checkTreeNode 12 85 10 [1,0,0,7,8,3,0,5,0,2,4] [9] [] t55303 = true := by
  decide +kernel
def t55302 : CertTree := (.conflictDup 2 4 8 11)
theorem t55302_ok : checkTreeNode 12 85 10 [1,0,8,7,0,3,0,5,9,2,4] [] [] t55302 = true := by
  decide +kernel
def t55301 : CertTree := (.branch false t91729 [(1,t91730),(4,t91731),(8,t91732)])
theorem t55301_ok : checkTreeNode 12 85 10 [1,0,8,7,0,3,9,5,0,2,4] [] [] t55301 = true := by
  dsimp only [t55301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91729_ok,t91730_ok,t91731_ok,t91732_ok]
  decide +kernel
def t55300 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55300_ok : checkTreeNode 12 85 10 [1,0,8,7,9,3,0,5,0,2,4] [] [] t55300 = true := by
  decide +kernel
def t55299 : CertTree := (.advance 0 2 t91728)
theorem t55299_ok : checkTreeNode 12 85 10 [1,9,8,7,0,3,0,5,0,2,4] [] [] t55299 = true := by
  dsimp only [t55299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91728_ok]
  decide +kernel
def t55298 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t55298_ok : checkTreeNode 12 85 10 [1,0,8,7,0,3,0,5,0,2,4] [9] [] t55298 = true := by
  decide +kernel
def t55297 : CertTree := (.branch false t91723 [(2,t91724),(4,t91725),(6,t91726),(8,t91727)])
theorem t55297_ok : checkTreeNode 12 85 10 [1,8,0,7,0,3,0,5,0,2,4] [] [] t55297 = true := by
  dsimp only [t55297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91723_ok,t91724_ok,t91725_ok,t91726_ok,t91727_ok]
  decide +kernel
def t55296 : CertTree := (.conflictDup 5 7 8 10)
theorem t55296_ok : checkTreeNode 12 85 10 [1,0,7,0,0,3,8,5,9,2,4] [] [] t55296 = true := by
  decide +kernel
def t55295 : CertTree := (.dual 50 [(2,p 0x2e5a502d271693111c83162882),(1,p 0x2e5a502d2716930f1c83122082),(7,p 0x14948910830e1882)] [])
theorem t55295_ok : checkTreeNode 12 85 10 [1,0,7,0,9,3,8,5,0,2,4] [] [] t55295 = true := by
  decide +kernel
def t55294 : CertTree := (.conflictDup 2 4 5 8)
theorem t55294_ok : checkTreeNode 12 85 10 [1,0,7,9,0,3,8,5,0,2,4] [] [] t55294 = true := by
  decide +kernel
def t55293 : CertTree := (.conflictDup 1 3 5 8)
theorem t55293_ok : checkTreeNode 12 85 10 [1,9,7,0,0,3,8,5,0,2,4] [] [] t55293 = true := by
  decide +kernel
def t55292 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t55292_ok : checkTreeNode 12 85 10 [1,0,7,0,0,3,8,5,0,2,4] [9] [] t55292 = true := by
  decide +kernel
def t55291 : CertTree := (.conflictDup 4 6 8 10)
theorem t55291_ok : checkTreeNode 12 85 10 [1,0,7,0,8,3,0,5,9,2,4] [] [] t55291 = true := by
  decide +kernel
def t55290 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb94940d10830e1882),(2,p 0xa1082)] [])
theorem t55290_ok : checkTreeNode 12 85 10 [1,0,7,0,8,3,9,5,0,2,4] [] [] t55290 = true := by
  decide +kernel
def t55289 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55289_ok : checkTreeNode 12 85 10 [1,0,7,9,8,3,0,5,0,2,4] [] [] t55289 = true := by
  decide +kernel
def t55288 : CertTree := (.advance 0 2 t91722)
theorem t55288_ok : checkTreeNode 12 85 10 [1,9,7,0,8,3,0,5,0,2,4] [] [] t55288 = true := by
  dsimp only [t55288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91722_ok]
  decide +kernel
def t55287 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55287_ok : checkTreeNode 12 85 10 [1,0,7,0,8,3,0,5,0,2,4] [9] [] t55287 = true := by
  decide +kernel
def t55286 : CertTree := (.conflictDup 2 4 8 11)
theorem t55286_ok : checkTreeNode 12 85 10 [1,0,7,8,0,3,0,5,9,2,4] [] [] t55286 = true := by
  decide +kernel
def t55285 : CertTree := (.branch false t91718 [(1,t91719),(4,t91720),(8,t91721)])
theorem t55285_ok : checkTreeNode 12 85 10 [1,0,7,8,0,3,9,5,0,2,4] [] [] t55285 = true := by
  dsimp only [t55285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91718_ok,t91719_ok,t91720_ok,t91721_ok]
  decide +kernel
def t55284 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55284_ok : checkTreeNode 12 85 10 [1,0,7,8,9,3,0,5,0,2,4] [] [] t55284 = true := by
  decide +kernel
def t55283 : CertTree := (.advance 0 2 t91717)
theorem t55283_ok : checkTreeNode 12 85 10 [1,9,7,8,0,3,0,5,0,2,4] [] [] t55283 = true := by
  dsimp only [t55283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91717_ok]
  decide +kernel
def t55282 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t55282_ok : checkTreeNode 12 85 10 [1,0,7,8,0,3,0,5,0,2,4] [9] [] t55282 = true := by
  decide +kernel
def t55281 : CertTree := (.branch false t91712 [(3,t91713),(4,t91714),(6,t91715),(8,t91716)])
theorem t55281_ok : checkTreeNode 12 85 10 [1,8,7,0,0,3,0,5,0,2,4] [] [] t55281 = true := by
  dsimp only [t55281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91712_ok,t91713_ok,t91714_ok,t91715_ok,t91716_ok]
  decide +kernel
def t55280 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t55280_ok : checkTreeNode 12 85 10 [1,7,0,0,0,3,0,5,9,2,4] [] [] t55280 = true := by
  decide +kernel
def t55279 : CertTree := (.branch false t91707 [(2,t91708),(3,t91709),(4,t91710),(8,t91711)])
theorem t55279_ok : checkTreeNode 12 85 10 [1,7,0,0,0,3,9,5,0,2,4] [] [] t55279 = true := by
  dsimp only [t55279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91707_ok,t91708_ok,t91709_ok,t91710_ok,t91711_ok]
  decide +kernel
def t55278 : CertTree := (.branch false t91702 [(2,t91703),(3,t91704),(6,t91705),(8,t91706)])
theorem t55278_ok : checkTreeNode 12 85 10 [1,7,0,0,9,3,0,5,0,2,4] [] [] t55278 = true := by
  dsimp only [t55278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91702_ok,t91703_ok,t91704_ok,t91705_ok,t91706_ok]
  decide +kernel
def t55277 : CertTree := (.branch false t91697 [(2,t91698),(4,t91699),(6,t91700),(8,t91701)])
theorem t55277_ok : checkTreeNode 12 85 10 [1,7,0,9,0,3,0,5,0,2,4] [] [] t55277 = true := by
  dsimp only [t55277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91697_ok,t91698_ok,t91699_ok,t91700_ok,t91701_ok]
  decide +kernel
def t55276 : CertTree := (.branch false t91692 [(3,t91693),(4,t91694),(6,t91695),(8,t91696)])
theorem t55276_ok : checkTreeNode 12 85 10 [1,7,9,0,0,3,0,5,0,2,4] [] [] t55276 = true := by
  dsimp only [t55276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91692_ok,t91693_ok,t91694_ok,t91695_ok,t91696_ok]
  decide +kernel
def t55275 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t55275_ok : checkTreeNode 12 85 10 [1,7,0,0,0,3,0,5,0,2,4] [9] [] t55275 = true := by
  decide +kernel
def t29570 : CertTree := (.conflictDup 4 6 8 10)
theorem t29570_ok : checkTreeNode 12 85 9 [1,0,0,0,7,3,0,5,8,2,4] [] [] t29570 = true := by
  decide +kernel
def t29569 : CertTree := (.dual 10005 [(429,p 0xb96940b49c5a4c2d252289a3082),(238,p 0xb96940b49c5a4c2d25226962882),(285,p 0x1238a1082),(1334,p 0x38a1082),(285,p 0xa1082)] [])
theorem t29569_ok : checkTreeNode 12 85 9 [1,0,0,0,7,3,8,5,0,2,4] [] [] t29569 = true := by
  decide +kernel
def t29568 : CertTree := (.branch false t55314 [(1,t55315),(2,t55316),(6,t55317),(8,t55318)])
theorem t29568_ok : checkTreeNode 12 85 9 [1,0,0,8,7,3,0,5,0,2,4] [] [] t29568 = true := by
  dsimp only [t29568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55314_ok,t55315_ok,t55316_ok,t55317_ok,t55318_ok]
  decide +kernel
def t29567 : CertTree := (.branch false t55309 [(1,t55310),(3,t55311),(6,t55312),(8,t55313)])
theorem t29567_ok : checkTreeNode 12 85 9 [1,0,8,0,7,3,0,5,0,2,4] [] [] t29567 = true := by
  dsimp only [t29567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55309_ok,t55310_ok,t55311_ok,t55312_ok,t55313_ok]
  decide +kernel
def t29566 : CertTree := (.advance 0 2 t55308)
theorem t29566_ok : checkTreeNode 12 85 9 [1,8,0,0,7,3,0,5,0,2,4] [] [] t29566 = true := by
  dsimp only [t29566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55308_ok]
  decide +kernel
def t29565 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t29565_ok : checkTreeNode 12 85 9 [1,0,0,0,7,3,0,5,0,2,4] [8] [] t29565 = true := by
  decide +kernel
def t29564 : CertTree := (.dual 10000 [(161,p 0x2e51cc4482906922082),(1291,p 0x2241cc3c62904922082),(483,p 0x2239cc34629048a1082)] [])
theorem t29564_ok : checkTreeNode 12 85 9 [1,0,0,7,0,3,0,5,8,2,4] [] [] t29564 = true := by
  decide +kernel
def t29563 : CertTree := (.dual 9999 [(556,p 0xb96940b49c5a4c4482907962882),(277,p 0xb96940b49c5a4c4482906922082),(1667,p 0x38a1082)] [])
theorem t29563_ok : checkTreeNode 12 85 9 [1,0,0,7,0,3,8,5,0,2,4] [] [] t29563 = true := by
  decide +kernel
def t29562 : CertTree := (.branch false t55303 [(1,t55304),(2,t55305),(6,t55306),(8,t55307)])
theorem t29562_ok : checkTreeNode 12 85 9 [1,0,0,7,8,3,0,5,0,2,4] [] [] t29562 = true := by
  dsimp only [t29562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55303_ok,t55304_ok,t55305_ok,t55306_ok,t55307_ok]
  decide +kernel
def t29561 : CertTree := (.branch false t55298 [(1,t55299),(4,t55300),(6,t55301),(8,t55302)])
theorem t29561_ok : checkTreeNode 12 85 9 [1,0,8,7,0,3,0,5,0,2,4] [] [] t29561 = true := by
  dsimp only [t29561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55298_ok,t55299_ok,t55300_ok,t55301_ok,t55302_ok]
  decide +kernel
def t29560 : CertTree := (.advance 0 2 t55297)
theorem t29560_ok : checkTreeNode 12 85 9 [1,8,0,7,0,3,0,5,0,2,4] [] [] t29560 = true := by
  dsimp only [t29560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55297_ok]
  decide +kernel
def t29559 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t29559_ok : checkTreeNode 12 85 9 [1,0,0,7,0,3,0,5,0,2,4] [8] [] t29559 = true := by
  decide +kernel
def t29558 : CertTree := (.dual 10000 [(86,p 0x2e51cc44d1883122082),(948,p 0x2641cc3cd1483122082),(259,p 0x2241cc3cd14830e1882),(690,p 0x88e730d14840e1882)] [])
theorem t29558_ok : checkTreeNode 12 85 9 [1,0,7,0,0,3,0,5,8,2,4] [] [] t29558 = true := by
  decide +kernel
def t29557 : CertTree := (.branch false t55292 [(1,t55293),(3,t55294),(4,t55295),(8,t55296)])
theorem t29557_ok : checkTreeNode 12 85 9 [1,0,7,0,0,3,8,5,0,2,4] [] [] t29557 = true := by
  dsimp only [t29557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55292_ok,t55293_ok,t55294_ok,t55295_ok,t55296_ok]
  decide +kernel
def t29556 : CertTree := (.branch false t55287 [(1,t55288),(3,t55289),(6,t55290),(8,t55291)])
theorem t29556_ok : checkTreeNode 12 85 9 [1,0,7,0,8,3,0,5,0,2,4] [] [] t29556 = true := by
  dsimp only [t29556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55287_ok,t55288_ok,t55289_ok,t55290_ok,t55291_ok]
  decide +kernel
def t29555 : CertTree := (.branch false t55282 [(1,t55283),(4,t55284),(6,t55285),(8,t55286)])
theorem t29555_ok : checkTreeNode 12 85 9 [1,0,7,8,0,3,0,5,0,2,4] [] [] t29555 = true := by
  dsimp only [t29555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55282_ok,t55283_ok,t55284_ok,t55285_ok,t55286_ok]
  decide +kernel
def t29554 : CertTree := (.advance 0 2 t55281)
theorem t29554_ok : checkTreeNode 12 85 9 [1,8,7,0,0,3,0,5,0,2,4] [] [] t29554 = true := by
  dsimp only [t29554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55281_ok]
  decide +kernel
def t29553 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t29553_ok : checkTreeNode 12 85 9 [1,0,7,0,0,3,0,5,0,2,4] [8] [] t29553 = true := by
  decide +kernel
def t29552 : CertTree := (.branch false t55275 [(2,t55276),(3,t55277),(4,t55278),(6,t55279),(8,t55280)])
theorem t29552_ok : checkTreeNode 12 85 9 [1,7,0,0,0,3,0,5,0,2,4] [] [] t29552 = true := by
  dsimp only [t29552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55275_ok,t55276_ok,t55277_ok,t55278_ok,t55279_ok,t55280_ok]
  decide +kernel
def t15049 : CertTree := (.dual 10001 [(234,p 0x5cb39879e6922082),(351,p 0x54739879a5922082),(351,p 0x4c739879a58e1882),(204,p 0x4c739879a48e1882),(410,p 0x3c739869648e1882),(146,p 0x3c739869648a1082),(29,p 0x3c739869638a1082),(1140,p 0x739c59238a1082)] [])
theorem t15049_ok : checkTreeNode 12 85 8 [1,0,0,0,0,3,0,5,7,2,4] [] [] t15049 = true := by
  decide +kernel
def t15048 : CertTree := (.dual 9998 [(833,p 0x172d2816938b49889e6922082),(1250,p 0x69238a1082),(1250,p 0x1238a1082)] [])
theorem t15048_ok : checkTreeNode 12 85 8 [1,0,0,0,0,3,7,5,0,2,4] [] [] t15048 = true := by
  decide +kernel
def t15047 : CertTree := (.branch false t29565 [(1,t29566),(2,t29567),(3,t29568),(6,t29569),(8,t29570)])
theorem t15047_ok : checkTreeNode 12 85 8 [1,0,0,0,7,3,0,5,0,2,4] [] [] t15047 = true := by
  dsimp only [t15047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29565_ok,t29566_ok,t29567_ok,t29568_ok,t29569_ok,t29570_ok]
  decide +kernel
def t15046 : CertTree := (.branch false t29559 [(1,t29560),(2,t29561),(4,t29562),(6,t29563),(8,t29564)])
theorem t15046_ok : checkTreeNode 12 85 8 [1,0,0,7,0,3,0,5,0,2,4] [] [] t15046 = true := by
  dsimp only [t15046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29559_ok,t29560_ok,t29561_ok,t29562_ok,t29563_ok,t29564_ok]
  decide +kernel
def t15045 : CertTree := (.branch false t29553 [(1,t29554),(3,t29555),(4,t29556),(6,t29557),(8,t29558)])
theorem t15045_ok : checkTreeNode 12 85 8 [1,0,7,0,0,3,0,5,0,2,4] [] [] t15045 = true := by
  dsimp only [t15045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29553_ok,t29554_ok,t29555_ok,t29556_ok,t29557_ok,t29558_ok]
  decide +kernel
def t15044 : CertTree := (.advance 0 2 t29552)
theorem t15044_ok : checkTreeNode 12 85 8 [1,7,0,0,0,3,0,5,0,2,4] [] [] t15044 = true := by
  dsimp only [t15044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29552_ok]
  decide +kernel
def t15043 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t15043_ok : checkTreeNode 12 85 8 [1,0,0,0,0,3,0,5,0,2,4] [7] [] t15043 = true := by
  decide +kernel
def t7057 : CertTree := (.branch false t15043 [(1,t15044),(2,t15045),(3,t15046),(4,t15047),(6,t15048),(8,t15049)])
theorem t7057_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,0,5,0,2,4] [] [] t7057 = true := by
  dsimp only [t7057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15043_ok,t15044_ok,t15045_ok,t15046_ok,t15047_ok,t15048_ok,t15049_ok]
  decide +kernel
def t2777 : CertTree := (.conflictDup 0 2 9 11)
theorem t2777_ok : checkTreeNode 12 85 6 [1,5,0,0,0,0,3,0,0,2,4] [] [] t2777 = true := by
  decide +kernel
def t2776 : CertTree := (.dual 48 [(2,p 0x5d72d072689e6962882),(1,p 0x5d725072279a5922082),(2,p 0x5d721072279a4922082),(3,p 0x5d121071e69638e1882),(1,p 0x421034b10840a1082)] [])
theorem t2776_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,3,0,0,2,4] [5] [] t2776 = true := by
  decide +kernel
def t2742 : CertTree := (.dual 2 [(1,p 0x133c739869248a1082)] [])
theorem t2742_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,0,0,5,2,4] [] [] t2742 = true := by
  decide +kernel
def t2741 : CertTree := (.advance 9 11 t7057)
theorem t2741_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,0,5,0,2,4] [] [] t2741 = true := by
  dsimp only [t2741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7057_ok]
  decide +kernel
end Pure12L85
