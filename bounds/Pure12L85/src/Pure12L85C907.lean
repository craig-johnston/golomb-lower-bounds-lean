import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t200733 : CertTree := (.conflictDup 3 5 8 11)
theorem t200733_ok : checkTreeNode 12 85 14 [4,1,0,11,10,7,9,3,13,6,2] [] [] t200733 = true := by
  decide +kernel
def t200732 : CertTree := (.conflictDup 0 4 4 8)
theorem t200732_ok : checkTreeNode 12 85 14 [4,1,13,11,10,7,9,3,0,6,2] [] [] t200732 = true := by
  decide +kernel
def t200731 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200731_ok : checkTreeNode 12 85 14 [4,1,0,11,10,7,9,3,0,6,2] [13] [] t200731 = true := by
  decide +kernel
def t200730 : CertTree := (.conflictDup 3 5 8 11)
theorem t200730_ok : checkTreeNode 12 85 14 [4,1,0,10,11,7,9,3,13,6,2] [] [] t200730 = true := by
  decide +kernel
def t200729 : CertTree := (.conflictDup 0 3 4 6)
theorem t200729_ok : checkTreeNode 12 85 14 [4,1,13,10,11,7,9,3,0,6,2] [] [] t200729 = true := by
  decide +kernel
def t200728 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200728_ok : checkTreeNode 12 85 14 [4,1,0,10,11,7,9,3,0,6,2] [13] [] t200728 = true := by
  decide +kernel
def t200727 : CertTree := (.conflictDup 3 5 8 11)
theorem t200727_ok : checkTreeNode 12 85 14 [4,1,10,12,9,7,0,3,13,6,2] [] [] t200727 = true := by
  decide +kernel
def t200726 : CertTree := (.conflictDup 4 6 6 8)
theorem t200726_ok : checkTreeNode 12 85 14 [4,1,10,12,9,7,13,3,0,6,2] [] [] t200726 = true := by
  decide +kernel
def t200725 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200725_ok : checkTreeNode 12 85 14 [4,1,10,12,9,7,0,3,0,6,2] [13] [] t200725 = true := by
  decide +kernel
def t200724 : CertTree := (.conflictDup 1 4 8 11)
theorem t200724_ok : checkTreeNode 12 85 14 [4,1,11,9,10,7,0,3,13,6,2] [] [] t200724 = true := by
  decide +kernel
def t200723 : CertTree := (.conflictDup 0 3 6 8)
theorem t200723_ok : checkTreeNode 12 85 14 [4,1,11,9,10,7,13,3,0,6,2] [] [] t200723 = true := by
  decide +kernel
def t200722 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200722_ok : checkTreeNode 12 85 14 [4,1,11,9,10,7,0,3,0,6,2] [13] [] t200722 = true := by
  decide +kernel
def t200721 : CertTree := (.conflictDup 5 7 8 10)
theorem t200721_ok : checkTreeNode 12 85 14 [4,1,9,0,11,7,12,3,13,6,2] [] [] t200721 = true := by
  decide +kernel
def t200720 : CertTree := (.conflictDup 2 4 5 8)
theorem t200720_ok : checkTreeNode 12 85 14 [4,1,9,13,11,7,12,3,0,6,2] [] [] t200720 = true := by
  decide +kernel
def t200719 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t200719_ok : checkTreeNode 12 85 14 [4,1,9,0,11,7,12,3,0,6,2] [13] [] t200719 = true := by
  decide +kernel
def t200718 : CertTree := (.conflictDup 2 4 8 11)
theorem t200718_ok : checkTreeNode 12 85 14 [4,1,9,12,11,7,0,3,13,6,2] [] [] t200718 = true := by
  decide +kernel
def t200717 : CertTree := (.conflictDup 3 5 5 8)
theorem t200717_ok : checkTreeNode 12 85 14 [4,1,9,12,11,7,13,3,0,6,2] [] [] t200717 = true := by
  decide +kernel
def t200716 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200716_ok : checkTreeNode 12 85 14 [4,1,9,12,11,7,0,3,0,6,2] [13] [] t200716 = true := by
  decide +kernel
def t200715 : CertTree := (.conflictDup 5 7 8 10)
theorem t200715_ok : checkTreeNode 12 85 14 [4,1,0,11,7,10,9,3,13,6,2] [] [] t200715 = true := by
  decide +kernel
def t200714 : CertTree := (.conflictDup 0 4 4 8)
theorem t200714_ok : checkTreeNode 12 85 14 [4,1,13,11,7,10,9,3,0,6,2] [] [] t200714 = true := by
  decide +kernel
def t200713 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200713_ok : checkTreeNode 12 85 14 [4,1,0,11,7,10,9,3,0,6,2] [13] [] t200713 = true := by
  decide +kernel
def t200712 : CertTree := (.dual 9998 [(385,p 0x2c518820c2),(1153,p 0x24418820c2)] [])
theorem t200712_ok : checkTreeNode 12 85 14 [4,1,0,10,7,11,9,3,13,6,2] [] [] t200712 = true := by
  decide +kernel
def t200711 : CertTree := (.conflictDup 2 4 5 8)
theorem t200711_ok : checkTreeNode 12 85 14 [4,1,13,10,7,11,9,3,0,6,2] [] [] t200711 = true := by
  decide +kernel
def t200710 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200710_ok : checkTreeNode 12 85 14 [4,1,0,10,7,11,9,3,0,6,2] [13] [] t200710 = true := by
  decide +kernel
def t200709 : CertTree := (.conflictDup 3 5 8 10)
theorem t200709_ok : checkTreeNode 12 85 14 [4,1,10,12,7,9,0,3,13,6,2] [] [] t200709 = true := by
  decide +kernel
def t200708 : CertTree := (.conflictDup 4 6 6 8)
theorem t200708_ok : checkTreeNode 12 85 14 [4,1,10,12,7,9,13,3,0,6,2] [] [] t200708 = true := by
  decide +kernel
def t200707 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200707_ok : checkTreeNode 12 85 14 [4,1,10,12,7,9,0,3,0,6,2] [13] [] t200707 = true := by
  decide +kernel
def t200706 : CertTree := (.dual 10000 [(10000,p 0x2108)] [])
theorem t200706_ok : checkTreeNode 12 85 14 [4,1,9,0,7,11,12,3,13,6,2] [] [] t200706 = true := by
  decide +kernel
def t200705 : CertTree := (.conflictDup 1 4 5 7)
theorem t200705_ok : checkTreeNode 12 85 14 [4,1,9,13,7,11,12,3,0,6,2] [] [] t200705 = true := by
  decide +kernel
def t200704 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t200704_ok : checkTreeNode 12 85 14 [4,1,9,0,7,11,12,3,0,6,2] [13] [] t200704 = true := by
  decide +kernel
def t200703 : CertTree := (.conflictDup 4 6 8 11)
theorem t200703_ok : checkTreeNode 12 85 14 [4,1,0,7,11,10,9,3,13,6,2] [] [] t200703 = true := by
  decide +kernel
def t200702 : CertTree := (.conflictDup 1 4 4 6)
theorem t200702_ok : checkTreeNode 12 85 14 [4,1,13,7,11,10,9,3,0,6,2] [] [] t200702 = true := by
  decide +kernel
def t200701 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200701_ok : checkTreeNode 12 85 14 [4,1,0,7,11,10,9,3,0,6,2] [13] [] t200701 = true := by
  decide +kernel
def t200700 : CertTree := (.conflictDup 4 6 8 11)
theorem t200700_ok : checkTreeNode 12 85 14 [4,1,0,7,10,11,9,3,13,6,2] [] [] t200700 = true := by
  decide +kernel
def t200699 : CertTree := (.conflictDup 2 4 5 7)
theorem t200699_ok : checkTreeNode 12 85 14 [4,1,13,7,10,11,9,3,0,6,2] [] [] t200699 = true := by
  decide +kernel
def t200698 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200698_ok : checkTreeNode 12 85 14 [4,1,0,7,10,11,9,3,0,6,2] [13] [] t200698 = true := by
  decide +kernel
def t184690 : CertTree := (.branch false t200731 [(2,t200732),(8,t200733)])
theorem t184690_ok : checkTreeNode 12 85 13 [4,1,0,11,10,7,9,3,0,6,2] [] [] t184690 = true := by
  dsimp only [t184690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200731_ok,t200732_ok,t200733_ok]
  decide +kernel
def t184689 : CertTree := (.branch false t200728 [(2,t200729),(8,t200730)])
theorem t184689_ok : checkTreeNode 12 85 13 [4,1,0,10,11,7,9,3,0,6,2] [] [] t184689 = true := by
  dsimp only [t184689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200728_ok,t200729_ok,t200730_ok]
  decide +kernel
def t184688 : CertTree := (.conflictDup 5 7 8 10)
theorem t184688_ok : checkTreeNode 12 85 13 [4,1,0,10,9,7,11,3,12,6,2] [] [] t184688 = true := by
  decide +kernel
def t184687 : CertTree := (.conflictDup 0 4 4 7)
theorem t184687_ok : checkTreeNode 12 85 13 [4,1,12,10,9,7,11,3,0,6,2] [] [] t184687 = true := by
  decide +kernel
def t184686 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184686_ok : checkTreeNode 12 85 13 [4,1,0,10,9,7,11,3,0,6,2] [12] [] t184686 = true := by
  decide +kernel
def t184685 : CertTree := (.conflictDup 0 3 7 9)
theorem t184685_ok : checkTreeNode 12 85 13 [4,1,10,0,9,7,0,3,12,6,2] [] [] t184685 = true := by
  decide +kernel
def t184684 : CertTree := (.conflictDup 0 3 6 8)
theorem t184684_ok : checkTreeNode 12 85 13 [4,1,10,0,9,7,12,3,0,6,2] [] [] t184684 = true := by
  decide +kernel
def t184683 : CertTree := (.branch false t200725 [(6,t200726),(8,t200727)])
theorem t184683_ok : checkTreeNode 12 85 13 [4,1,10,12,9,7,0,3,0,6,2] [] [] t184683 = true := by
  dsimp only [t184683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200725_ok,t200726_ok,t200727_ok]
  decide +kernel
def t184682 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t184682_ok : checkTreeNode 12 85 13 [4,1,10,0,9,7,0,3,0,6,2] [12] [] t184682 = true := by
  decide +kernel
def t184681 : CertTree := (.conflictDup 5 7 8 10)
theorem t184681_ok : checkTreeNode 12 85 13 [4,1,0,9,10,7,11,3,12,6,2] [] [] t184681 = true := by
  decide +kernel
def t184680 : CertTree := (.conflictDup 2 4 5 8)
theorem t184680_ok : checkTreeNode 12 85 13 [4,1,12,9,10,7,11,3,0,6,2] [] [] t184680 = true := by
  decide +kernel
def t184679 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184679_ok : checkTreeNode 12 85 13 [4,1,0,9,10,7,11,3,0,6,2] [12] [] t184679 = true := by
  decide +kernel
def t184678 : CertTree := (.branch false t200722 [(6,t200723),(8,t200724)])
theorem t184678_ok : checkTreeNode 12 85 13 [4,1,11,9,10,7,0,3,0,6,2] [] [] t184678 = true := by
  dsimp only [t184678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200722_ok,t200723_ok,t200724_ok]
  decide +kernel
def t184677 : CertTree := (.conflictDup 1 4 8 11)
theorem t184677_ok : checkTreeNode 12 85 13 [4,1,10,9,0,7,0,3,12,6,2] [] [] t184677 = true := by
  decide +kernel
def t184676 : CertTree := (.conflictDup 0 3 6 8)
theorem t184676_ok : checkTreeNode 12 85 13 [4,1,10,9,0,7,12,3,0,6,2] [] [] t184676 = true := by
  decide +kernel
def t184675 : CertTree := (.conflictDup 2 4 4 6)
theorem t184675_ok : checkTreeNode 12 85 13 [4,1,10,9,12,7,0,3,0,6,2] [] [] t184675 = true := by
  decide +kernel
def t184674 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t184674_ok : checkTreeNode 12 85 13 [4,1,10,9,0,7,0,3,0,6,2] [12] [] t184674 = true := by
  decide +kernel
def t184673 : CertTree := (.conflictDup 4 6 8 10)
theorem t184673_ok : checkTreeNode 12 85 13 [4,1,9,0,11,7,0,3,12,6,2] [] [] t184673 = true := by
  decide +kernel
def t184672 : CertTree := (.branch false t200719 [(3,t200720),(8,t200721)])
theorem t184672_ok : checkTreeNode 12 85 13 [4,1,9,0,11,7,12,3,0,6,2] [] [] t184672 = true := by
  dsimp only [t184672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200719_ok,t200720_ok,t200721_ok]
  decide +kernel
def t184671 : CertTree := (.branch false t200716 [(6,t200717),(8,t200718)])
theorem t184671_ok : checkTreeNode 12 85 13 [4,1,9,12,11,7,0,3,0,6,2] [] [] t184671 = true := by
  dsimp only [t184671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200716_ok,t200717_ok,t200718_ok]
  decide +kernel
def t184670 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t184670_ok : checkTreeNode 12 85 13 [4,1,9,0,11,7,0,3,0,6,2] [12] [] t184670 = true := by
  decide +kernel
def t184669 : CertTree := (.branch false t200713 [(2,t200714),(8,t200715)])
theorem t184669_ok : checkTreeNode 12 85 13 [4,1,0,11,7,10,9,3,0,6,2] [] [] t184669 = true := by
  dsimp only [t184669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200713_ok,t200714_ok,t200715_ok]
  decide +kernel
def t184668 : CertTree := (.branch false t200710 [(2,t200711),(8,t200712)])
theorem t184668_ok : checkTreeNode 12 85 13 [4,1,0,10,7,11,9,3,0,6,2] [] [] t184668 = true := by
  dsimp only [t184668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200710_ok,t200711_ok,t200712_ok]
  decide +kernel
def t184667 : CertTree := (.conflictDup 3 5 8 10)
theorem t184667_ok : checkTreeNode 12 85 13 [4,1,0,11,7,9,10,3,12,6,2] [] [] t184667 = true := by
  decide +kernel
def t184666 : CertTree := (.conflictDup 1 3 6 8)
theorem t184666_ok : checkTreeNode 12 85 13 [4,1,12,11,7,9,10,3,0,6,2] [] [] t184666 = true := by
  decide +kernel
def t184665 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184665_ok : checkTreeNode 12 85 13 [4,1,0,11,7,9,10,3,0,6,2] [12] [] t184665 = true := by
  decide +kernel
def t184664 : CertTree := (.conflictDup 5 7 8 11)
theorem t184664_ok : checkTreeNode 12 85 13 [4,1,0,10,7,9,11,3,12,6,2] [] [] t184664 = true := by
  decide +kernel
def t184663 : CertTree := (.conflictDup 1 4 5 8)
theorem t184663_ok : checkTreeNode 12 85 13 [4,1,12,10,7,9,11,3,0,6,2] [] [] t184663 = true := by
  decide +kernel
def t184662 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184662_ok : checkTreeNode 12 85 13 [4,1,0,10,7,9,11,3,0,6,2] [12] [] t184662 = true := by
  decide +kernel
def t184661 : CertTree := (.conflictDup 0 3 7 9)
theorem t184661_ok : checkTreeNode 12 85 13 [4,1,10,0,7,9,0,3,12,6,2] [] [] t184661 = true := by
  decide +kernel
def t184660 : CertTree := (.conflictDup 0 3 6 8)
theorem t184660_ok : checkTreeNode 12 85 13 [4,1,10,0,7,9,12,3,0,6,2] [] [] t184660 = true := by
  decide +kernel
def t184659 : CertTree := (.branch false t200707 [(6,t200708),(8,t200709)])
theorem t184659_ok : checkTreeNode 12 85 13 [4,1,10,12,7,9,0,3,0,6,2] [] [] t184659 = true := by
  dsimp only [t184659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200707_ok,t200708_ok,t200709_ok]
  decide +kernel
def t184658 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t184658_ok : checkTreeNode 12 85 13 [4,1,10,0,7,9,0,3,0,6,2] [12] [] t184658 = true := by
  decide +kernel
def t184657 : CertTree := (.conflictDup 4 6 8 10)
theorem t184657_ok : checkTreeNode 12 85 13 [4,1,0,9,7,11,10,3,12,6,2] [] [] t184657 = true := by
  decide +kernel
def t184656 : CertTree := (.conflictDup 1 3 6 8)
theorem t184656_ok : checkTreeNode 12 85 13 [4,1,12,9,7,11,10,3,0,6,2] [] [] t184656 = true := by
  decide +kernel
def t184655 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184655_ok : checkTreeNode 12 85 13 [4,1,0,9,7,11,10,3,0,6,2] [12] [] t184655 = true := by
  decide +kernel
def t184654 : CertTree := (.conflictDup 5 7 7 10)
theorem t184654_ok : checkTreeNode 12 85 13 [4,1,0,9,7,10,11,3,12,6,2] [] [] t184654 = true := by
  decide +kernel
def t184653 : CertTree := (.conflictDup 2 4 5 7)
theorem t184653_ok : checkTreeNode 12 85 13 [4,1,12,9,7,10,11,3,0,6,2] [] [] t184653 = true := by
  decide +kernel
def t184652 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184652_ok : checkTreeNode 12 85 13 [4,1,0,9,7,10,11,3,0,6,2] [12] [] t184652 = true := by
  decide +kernel
def t184651 : CertTree := (.conflictDup 4 6 8 10)
theorem t184651_ok : checkTreeNode 12 85 13 [4,1,9,0,7,11,0,3,12,6,2] [] [] t184651 = true := by
  decide +kernel
def t184650 : CertTree := (.branch false t200704 [(3,t200705),(8,t200706)])
theorem t184650_ok : checkTreeNode 12 85 13 [4,1,9,0,7,11,12,3,0,6,2] [] [] t184650 = true := by
  dsimp only [t184650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200704_ok,t200705_ok,t200706_ok]
  decide +kernel
def t184649 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t184649_ok : checkTreeNode 12 85 13 [4,1,9,12,7,11,0,3,0,6,2] [] [] t184649 = true := by
  decide +kernel
def t184648 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t184648_ok : checkTreeNode 12 85 13 [4,1,9,0,7,11,0,3,0,6,2] [12] [] t184648 = true := by
  decide +kernel
def t184647 : CertTree := (.branch false t200701 [(2,t200702),(8,t200703)])
theorem t184647_ok : checkTreeNode 12 85 13 [4,1,0,7,11,10,9,3,0,6,2] [] [] t184647 = true := by
  dsimp only [t184647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200701_ok,t200702_ok,t200703_ok]
  decide +kernel
def t184646 : CertTree := (.branch false t200698 [(2,t200699),(8,t200700)])
theorem t184646_ok : checkTreeNode 12 85 13 [4,1,0,7,10,11,9,3,0,6,2] [] [] t184646 = true := by
  dsimp only [t184646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200698_ok,t200699_ok,t200700_ok]
  decide +kernel
def t184645 : CertTree := (.conflictDup 4 6 8 11)
theorem t184645_ok : checkTreeNode 12 85 13 [4,1,0,7,11,9,10,3,12,6,2] [] [] t184645 = true := by
  decide +kernel
def t184644 : CertTree := (.conflictDup 1 3 6 8)
theorem t184644_ok : checkTreeNode 12 85 13 [4,1,12,7,11,9,10,3,0,6,2] [] [] t184644 = true := by
  decide +kernel
def t184643 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184643_ok : checkTreeNode 12 85 13 [4,1,0,7,11,9,10,3,0,6,2] [12] [] t184643 = true := by
  decide +kernel
def t184642 : CertTree := (.conflictDup 5 7 8 11)
theorem t184642_ok : checkTreeNode 12 85 13 [4,1,0,7,10,9,11,3,12,6,2] [] [] t184642 = true := by
  decide +kernel
def t184641 : CertTree := (.conflictDup 1 4 5 7)
theorem t184641_ok : checkTreeNode 12 85 13 [4,1,12,7,10,9,11,3,0,6,2] [] [] t184641 = true := by
  decide +kernel
def t184640 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184640_ok : checkTreeNode 12 85 13 [4,1,0,7,10,9,11,3,0,6,2] [12] [] t184640 = true := by
  decide +kernel
def t184639 : CertTree := (.conflictDup 4 6 8 11)
theorem t184639_ok : checkTreeNode 12 85 13 [4,1,0,7,9,11,10,3,12,6,2] [] [] t184639 = true := by
  decide +kernel
def t184638 : CertTree := (.conflictDup 1 3 6 8)
theorem t184638_ok : checkTreeNode 12 85 13 [4,1,12,7,9,11,10,3,0,6,2] [] [] t184638 = true := by
  decide +kernel
def t184637 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184637_ok : checkTreeNode 12 85 13 [4,1,0,7,9,11,10,3,0,6,2] [12] [] t184637 = true := by
  decide +kernel
def t184636 : CertTree := (.conflictDup 5 7 7 10)
theorem t184636_ok : checkTreeNode 12 85 13 [4,1,0,7,9,10,11,3,12,6,2] [] [] t184636 = true := by
  decide +kernel
def t184635 : CertTree := (.conflictDup 0 4 5 8)
theorem t184635_ok : checkTreeNode 12 85 13 [4,1,12,7,9,10,11,3,0,6,2] [] [] t184635 = true := by
  decide +kernel
def t184634 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184634_ok : checkTreeNode 12 85 13 [4,1,0,7,9,10,11,3,0,6,2] [12] [] t184634 = true := by
  decide +kernel
def t155333 : CertTree := (.conflictDup 5 8 8 11)
theorem t155333_ok : checkTreeNode 12 85 12 [4,1,0,0,10,7,9,3,11,6,2] [] [] t155333 = true := by
  decide +kernel
def t155332 : CertTree := (.advance 6 8 t184690)
theorem t155332_ok : checkTreeNode 12 85 12 [4,1,0,11,10,7,9,3,0,6,2] [] [] t155332 = true := by
  dsimp only [t155332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184690_ok]
  decide +kernel
def t155331 : CertTree := (.conflictDup 1 3 6 8)
theorem t155331_ok : checkTreeNode 12 85 12 [4,1,11,0,10,7,9,3,0,6,2] [] [] t155331 = true := by
  decide +kernel
def t155330 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155330_ok : checkTreeNode 12 85 12 [4,1,0,0,10,7,9,3,0,6,2] [11] [] t155330 = true := by
  decide +kernel
def t155329 : CertTree := (.conflictDup 5 8 8 11)
theorem t155329_ok : checkTreeNode 12 85 12 [4,1,0,10,0,7,9,3,11,6,2] [] [] t155329 = true := by
  decide +kernel
def t155328 : CertTree := (.advance 6 8 t184689)
theorem t155328_ok : checkTreeNode 12 85 12 [4,1,0,10,11,7,9,3,0,6,2] [] [] t155328 = true := by
  dsimp only [t155328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184689_ok]
  decide +kernel
def t155327 : CertTree := (.conflictDup 1 3 6 8)
theorem t155327_ok : checkTreeNode 12 85 12 [4,1,11,10,0,7,9,3,0,6,2] [] [] t155327 = true := by
  decide +kernel
def t155326 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155326_ok : checkTreeNode 12 85 12 [4,1,0,10,0,7,9,3,0,6,2] [11] [] t155326 = true := by
  decide +kernel
def t155325 : CertTree := (.conflictDup 5 7 8 10)
theorem t155325_ok : checkTreeNode 12 85 12 [4,1,0,0,9,7,10,3,11,6,2] [] [] t155325 = true := by
  decide +kernel
def t155324 : CertTree := (.conflictDup 3 5 5 8)
theorem t155324_ok : checkTreeNode 12 85 12 [4,1,0,11,9,7,10,3,0,6,2] [] [] t155324 = true := by
  decide +kernel
def t155323 : CertTree := (.conflictDup 0 3 4 6)
theorem t155323_ok : checkTreeNode 12 85 12 [4,1,11,0,9,7,10,3,0,6,2] [] [] t155323 = true := by
  decide +kernel
def t155322 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155322_ok : checkTreeNode 12 85 12 [4,1,0,0,9,7,10,3,0,6,2] [11] [] t155322 = true := by
  decide +kernel
def t155321 : CertTree := (.conflictDup 3 5 8 11)
theorem t155321_ok : checkTreeNode 12 85 12 [4,1,0,10,9,7,0,3,11,6,2] [] [] t155321 = true := by
  decide +kernel
def t155320 : CertTree := (.branch false t184686 [(2,t184687),(8,t184688)])
theorem t155320_ok : checkTreeNode 12 85 12 [4,1,0,10,9,7,11,3,0,6,2] [] [] t155320 = true := by
  dsimp only [t155320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184686_ok,t184687_ok,t184688_ok]
  decide +kernel
def t155319 : CertTree := (.conflictDup 0 3 4 6)
theorem t155319_ok : checkTreeNode 12 85 12 [4,1,11,10,9,7,0,3,0,6,2] [] [] t155319 = true := by
  decide +kernel
def t155318 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155318_ok : checkTreeNode 12 85 12 [4,1,0,10,9,7,0,3,0,6,2] [11] [] t155318 = true := by
  decide +kernel
def t155317 : CertTree := (.branch false t184682 [(3,t184683),(6,t184684),(8,t184685)])
theorem t155317_ok : checkTreeNode 12 85 12 [4,1,10,0,9,7,0,3,0,6,2] [] [] t155317 = true := by
  dsimp only [t155317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184682_ok,t184683_ok,t184684_ok,t184685_ok]
  decide +kernel
def t155316 : CertTree := (.conflictDup 5 7 8 10)
theorem t155316_ok : checkTreeNode 12 85 12 [4,1,0,9,0,7,10,3,11,6,2] [] [] t155316 = true := by
  decide +kernel
def t155315 : CertTree := (.conflictDup 3 5 5 8)
theorem t155315_ok : checkTreeNode 12 85 12 [4,1,0,9,11,7,10,3,0,6,2] [] [] t155315 = true := by
  decide +kernel
def t155314 : CertTree := (.conflictDup 2 4 5 8)
theorem t155314_ok : checkTreeNode 12 85 12 [4,1,11,9,0,7,10,3,0,6,2] [] [] t155314 = true := by
  decide +kernel
def t155313 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155313_ok : checkTreeNode 12 85 12 [4,1,0,9,0,7,10,3,0,6,2] [11] [] t155313 = true := by
  decide +kernel
def t155312 : CertTree := (.conflictDup 3 5 8 11)
theorem t155312_ok : checkTreeNode 12 85 12 [4,1,0,9,10,7,0,3,11,6,2] [] [] t155312 = true := by
  decide +kernel
def t155311 : CertTree := (.branch false t184679 [(2,t184680),(8,t184681)])
theorem t155311_ok : checkTreeNode 12 85 12 [4,1,0,9,10,7,11,3,0,6,2] [] [] t155311 = true := by
  dsimp only [t155311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184679_ok,t184680_ok,t184681_ok]
  decide +kernel
def t155310 : CertTree := (.advance 1 3 t184678)
theorem t155310_ok : checkTreeNode 12 85 12 [4,1,11,9,10,7,0,3,0,6,2] [] [] t155310 = true := by
  dsimp only [t155310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184678_ok]
  decide +kernel
def t155309 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155309_ok : checkTreeNode 12 85 12 [4,1,0,9,10,7,0,3,0,6,2] [11] [] t155309 = true := by
  decide +kernel
def t155308 : CertTree := (.branch false t184674 [(4,t184675),(6,t184676),(8,t184677)])
theorem t155308_ok : checkTreeNode 12 85 12 [4,1,10,9,0,7,0,3,0,6,2] [] [] t155308 = true := by
  dsimp only [t155308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184674_ok,t184675_ok,t184676_ok,t184677_ok]
  decide +kernel
def t155307 : CertTree := (.conflictDup 0 3 7 9)
theorem t155307_ok : checkTreeNode 12 85 12 [4,1,9,0,0,7,0,3,11,6,2] [] [] t155307 = true := by
  decide +kernel
def t155306 : CertTree := (.conflictDup 0 3 6 8)
theorem t155306_ok : checkTreeNode 12 85 12 [4,1,9,0,0,7,11,3,0,6,2] [] [] t155306 = true := by
  decide +kernel
def t155305 : CertTree := (.branch false t184670 [(3,t184671),(6,t184672),(8,t184673)])
theorem t155305_ok : checkTreeNode 12 85 12 [4,1,9,0,11,7,0,3,0,6,2] [] [] t155305 = true := by
  dsimp only [t155305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184670_ok,t184671_ok,t184672_ok,t184673_ok]
  decide +kernel
def t155304 : CertTree := (.dual 10002 [(1667,p 0xb96941120e61a2948),(3333,p 0x739c294a)] [])
theorem t155304_ok : checkTreeNode 12 85 12 [4,1,9,11,0,7,0,3,0,6,2] [] [] t155304 = true := by
  decide +kernel
def t155303 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t155303_ok : checkTreeNode 12 85 12 [4,1,9,0,0,7,0,3,0,6,2] [11] [] t155303 = true := by
  decide +kernel
def t155302 : CertTree := (.conflictDup 5 7 8 11)
theorem t155302_ok : checkTreeNode 12 85 12 [4,1,0,0,7,10,9,3,11,6,2] [] [] t155302 = true := by
  decide +kernel
def t155301 : CertTree := (.advance 6 8 t184669)
theorem t155301_ok : checkTreeNode 12 85 12 [4,1,0,11,7,10,9,3,0,6,2] [] [] t155301 = true := by
  dsimp only [t155301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184669_ok]
  decide +kernel
def t155300 : CertTree := (.conflictDup 1 3 6 8)
theorem t155300_ok : checkTreeNode 12 85 12 [4,1,11,0,7,10,9,3,0,6,2] [] [] t155300 = true := by
  decide +kernel
def t155299 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155299_ok : checkTreeNode 12 85 12 [4,1,0,0,7,10,9,3,0,6,2] [11] [] t155299 = true := by
  decide +kernel
def t155298 : CertTree := (.conflictDup 3 5 8 10)
theorem t155298_ok : checkTreeNode 12 85 12 [4,1,0,10,7,0,9,3,11,6,2] [] [] t155298 = true := by
  decide +kernel
def t155297 : CertTree := (.advance 6 8 t184668)
theorem t155297_ok : checkTreeNode 12 85 12 [4,1,0,10,7,11,9,3,0,6,2] [] [] t155297 = true := by
  dsimp only [t155297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184668_ok]
  decide +kernel
def t155296 : CertTree := (.conflictDup 1 3 6 8)
theorem t155296_ok : checkTreeNode 12 85 12 [4,1,11,10,7,0,9,3,0,6,2] [] [] t155296 = true := by
  decide +kernel
def t155295 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t155295_ok : checkTreeNode 12 85 12 [4,1,0,10,7,0,9,3,0,6,2] [11] [] t155295 = true := by
  decide +kernel
def t155294 : CertTree := (.conflictDup 5 7 8 11)
theorem t155294_ok : checkTreeNode 12 85 12 [4,1,0,0,7,9,10,3,11,6,2] [] [] t155294 = true := by
  decide +kernel
def t155293 : CertTree := (.branch false t184665 [(2,t184666),(8,t184667)])
theorem t155293_ok : checkTreeNode 12 85 12 [4,1,0,11,7,9,10,3,0,6,2] [] [] t155293 = true := by
  dsimp only [t155293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184665_ok,t184666_ok,t184667_ok]
  decide +kernel
def t155292 : CertTree := (.conflictDup 0 3 4 6)
theorem t155292_ok : checkTreeNode 12 85 12 [4,1,11,0,7,9,10,3,0,6,2] [] [] t155292 = true := by
  decide +kernel
def t155291 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155291_ok : checkTreeNode 12 85 12 [4,1,0,0,7,9,10,3,0,6,2] [11] [] t155291 = true := by
  decide +kernel
def t155290 : CertTree := (.conflictDup 3 5 8 10)
theorem t155290_ok : checkTreeNode 12 85 12 [4,1,0,10,7,9,0,3,11,6,2] [] [] t155290 = true := by
  decide +kernel
def t155289 : CertTree := (.branch false t184662 [(2,t184663),(8,t184664)])
theorem t155289_ok : checkTreeNode 12 85 12 [4,1,0,10,7,9,11,3,0,6,2] [] [] t155289 = true := by
  dsimp only [t155289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184662_ok,t184663_ok,t184664_ok]
  decide +kernel
def t155288 : CertTree := (.conflictDup 0 3 4 6)
theorem t155288_ok : checkTreeNode 12 85 12 [4,1,11,10,7,9,0,3,0,6,2] [] [] t155288 = true := by
  decide +kernel
def t155287 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155287_ok : checkTreeNode 12 85 12 [4,1,0,10,7,9,0,3,0,6,2] [11] [] t155287 = true := by
  decide +kernel
def t155286 : CertTree := (.branch false t184658 [(3,t184659),(6,t184660),(8,t184661)])
theorem t155286_ok : checkTreeNode 12 85 12 [4,1,10,0,7,9,0,3,0,6,2] [] [] t155286 = true := by
  dsimp only [t155286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184658_ok,t184659_ok,t184660_ok,t184661_ok]
  decide +kernel
def t155285 : CertTree := (.dual 25 [(1,p 0x4c831439882c518828c2),(1,p 0x4c831439882c518820c2),(1,p 0x44731439882c518820c2)] [])
theorem t155285_ok : checkTreeNode 12 85 12 [4,1,0,9,7,0,10,3,11,6,2] [] [] t155285 = true := by
  decide +kernel
def t155284 : CertTree := (.branch false t184655 [(2,t184656),(8,t184657)])
theorem t155284_ok : checkTreeNode 12 85 12 [4,1,0,9,7,11,10,3,0,6,2] [] [] t155284 = true := by
  dsimp only [t155284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184655_ok,t184656_ok,t184657_ok]
  decide +kernel
def t155283 : CertTree := (.conflictDup 0 3 3 5)
theorem t155283_ok : checkTreeNode 12 85 12 [4,1,11,9,7,0,10,3,0,6,2] [] [] t155283 = true := by
  decide +kernel
def t155282 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t155282_ok : checkTreeNode 12 85 12 [4,1,0,9,7,0,10,3,0,6,2] [11] [] t155282 = true := by
  decide +kernel
def t155281 : CertTree := (.conflictDup 4 6 8 10)
theorem t155281_ok : checkTreeNode 12 85 12 [4,1,0,9,7,10,0,3,11,6,2] [] [] t155281 = true := by
  decide +kernel
def t155280 : CertTree := (.branch false t184652 [(2,t184653),(8,t184654)])
theorem t155280_ok : checkTreeNode 12 85 12 [4,1,0,9,7,10,11,3,0,6,2] [] [] t155280 = true := by
  dsimp only [t155280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184652_ok,t184653_ok,t184654_ok]
  decide +kernel
def t155279 : CertTree := (.conflictDup 0 3 3 5)
theorem t155279_ok : checkTreeNode 12 85 12 [4,1,11,9,7,10,0,3,0,6,2] [] [] t155279 = true := by
  decide +kernel
def t155278 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155278_ok : checkTreeNode 12 85 12 [4,1,0,9,7,10,0,3,0,6,2] [11] [] t155278 = true := by
  decide +kernel
def t155277 : CertTree := (.conflictDup 0 3 7 9)
theorem t155277_ok : checkTreeNode 12 85 12 [4,1,9,0,7,0,0,3,11,6,2] [] [] t155277 = true := by
  decide +kernel
def t155276 : CertTree := (.conflictDup 0 3 6 8)
theorem t155276_ok : checkTreeNode 12 85 12 [4,1,9,0,7,0,11,3,0,6,2] [] [] t155276 = true := by
  decide +kernel
def t155275 : CertTree := (.branch false t184648 [(3,t184649),(6,t184650),(8,t184651)])
theorem t155275_ok : checkTreeNode 12 85 12 [4,1,9,0,7,11,0,3,0,6,2] [] [] t155275 = true := by
  dsimp only [t155275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184648_ok,t184649_ok,t184650_ok,t184651_ok]
  decide +kernel
def t155274 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t155274_ok : checkTreeNode 12 85 12 [4,1,9,11,7,0,0,3,0,6,2] [] [] t155274 = true := by
  decide +kernel
def t155273 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t155273_ok : checkTreeNode 12 85 12 [4,1,9,0,7,0,0,3,0,6,2] [11] [] t155273 = true := by
  decide +kernel
def t155272 : CertTree := (.conflictDup 5 7 8 11)
theorem t155272_ok : checkTreeNode 12 85 12 [4,1,0,7,0,10,9,3,11,6,2] [] [] t155272 = true := by
  decide +kernel
def t155271 : CertTree := (.advance 6 8 t184647)
theorem t155271_ok : checkTreeNode 12 85 12 [4,1,0,7,11,10,9,3,0,6,2] [] [] t155271 = true := by
  dsimp only [t155271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184647_ok]
  decide +kernel
def t155270 : CertTree := (.conflictDup 1 3 6 8)
theorem t155270_ok : checkTreeNode 12 85 12 [4,1,11,7,0,10,9,3,0,6,2] [] [] t155270 = true := by
  decide +kernel
def t155269 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155269_ok : checkTreeNode 12 85 12 [4,1,0,7,0,10,9,3,0,6,2] [11] [] t155269 = true := by
  decide +kernel
def t155268 : CertTree := (.conflictDup 3 5 8 10)
theorem t155268_ok : checkTreeNode 12 85 12 [4,1,0,7,10,0,9,3,11,6,2] [] [] t155268 = true := by
  decide +kernel
def t155267 : CertTree := (.advance 6 8 t184646)
theorem t155267_ok : checkTreeNode 12 85 12 [4,1,0,7,10,11,9,3,0,6,2] [] [] t155267 = true := by
  dsimp only [t155267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184646_ok]
  decide +kernel
def t155266 : CertTree := (.conflictDup 1 3 6 8)
theorem t155266_ok : checkTreeNode 12 85 12 [4,1,11,7,10,0,9,3,0,6,2] [] [] t155266 = true := by
  decide +kernel
def t155265 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t155265_ok : checkTreeNode 12 85 12 [4,1,0,7,10,0,9,3,0,6,2] [11] [] t155265 = true := by
  decide +kernel
def t155264 : CertTree := (.conflictDup 5 7 8 11)
theorem t155264_ok : checkTreeNode 12 85 12 [4,1,0,7,0,9,10,3,11,6,2] [] [] t155264 = true := by
  decide +kernel
def t155263 : CertTree := (.branch false t184643 [(2,t184644),(8,t184645)])
theorem t155263_ok : checkTreeNode 12 85 12 [4,1,0,7,11,9,10,3,0,6,2] [] [] t155263 = true := by
  dsimp only [t155263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184643_ok,t184644_ok,t184645_ok]
  decide +kernel
def t155262 : CertTree := (.conflictDup 1 4 5 7)
theorem t155262_ok : checkTreeNode 12 85 12 [4,1,11,7,0,9,10,3,0,6,2] [] [] t155262 = true := by
  decide +kernel
def t155261 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155261_ok : checkTreeNode 12 85 12 [4,1,0,7,0,9,10,3,0,6,2] [11] [] t155261 = true := by
  decide +kernel
def t155260 : CertTree := (.conflictDup 4 6 8 11)
theorem t155260_ok : checkTreeNode 12 85 12 [4,1,0,7,10,9,0,3,11,6,2] [] [] t155260 = true := by
  decide +kernel
def t155259 : CertTree := (.branch false t184640 [(2,t184641),(8,t184642)])
theorem t155259_ok : checkTreeNode 12 85 12 [4,1,0,7,10,9,11,3,0,6,2] [] [] t155259 = true := by
  dsimp only [t155259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184640_ok,t184641_ok,t184642_ok]
  decide +kernel
def t155258 : CertTree := (.conflictDup 1 4 4 6)
theorem t155258_ok : checkTreeNode 12 85 12 [4,1,11,7,10,9,0,3,0,6,2] [] [] t155258 = true := by
  decide +kernel
def t155257 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155257_ok : checkTreeNode 12 85 12 [4,1,0,7,10,9,0,3,0,6,2] [11] [] t155257 = true := by
  decide +kernel
def t155256 : CertTree := (.dual 25 [(1,p 0x4c831439882c518828c2),(1,p 0x4c831439882c518820c2),(1,p 0x44731439882c518820c2)] [])
theorem t155256_ok : checkTreeNode 12 85 12 [4,1,0,7,9,0,10,3,11,6,2] [] [] t155256 = true := by
  decide +kernel
def t155255 : CertTree := (.branch false t184637 [(2,t184638),(8,t184639)])
theorem t155255_ok : checkTreeNode 12 85 12 [4,1,0,7,9,11,10,3,0,6,2] [] [] t155255 = true := by
  dsimp only [t155255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184637_ok,t184638_ok,t184639_ok]
  decide +kernel
def t155254 : CertTree := (.conflictDup 0 3 3 5)
theorem t155254_ok : checkTreeNode 12 85 12 [4,1,11,7,9,0,10,3,0,6,2] [] [] t155254 = true := by
  decide +kernel
def t155253 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t155253_ok : checkTreeNode 12 85 12 [4,1,0,7,9,0,10,3,0,6,2] [11] [] t155253 = true := by
  decide +kernel
def t155252 : CertTree := (.conflictDup 4 6 8 11)
theorem t155252_ok : checkTreeNode 12 85 12 [4,1,0,7,9,10,0,3,11,6,2] [] [] t155252 = true := by
  decide +kernel
def t155251 : CertTree := (.branch false t184634 [(2,t184635),(8,t184636)])
theorem t155251_ok : checkTreeNode 12 85 12 [4,1,0,7,9,10,11,3,0,6,2] [] [] t155251 = true := by
  dsimp only [t155251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184634_ok,t184635_ok,t184636_ok]
  decide +kernel
def t155250 : CertTree := (.conflictDup 1 4 4 6)
theorem t155250_ok : checkTreeNode 12 85 12 [4,1,11,7,9,10,0,3,0,6,2] [] [] t155250 = true := by
  decide +kernel
def t155249 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155249_ok : checkTreeNode 12 85 12 [4,1,0,7,9,10,0,3,0,6,2] [11] [] t155249 = true := by
  decide +kernel
def t115218 : CertTree := (.conflictDup 5 7 8 10)
theorem t115218_ok : checkTreeNode 12 85 11 [4,1,0,0,0,7,9,3,10,6,2] [] [] t115218 = true := by
  decide +kernel
def t115217 : CertTree := (.branch false t155330 [(2,t155331),(3,t155332),(8,t155333)])
theorem t115217_ok : checkTreeNode 12 85 11 [4,1,0,0,10,7,9,3,0,6,2] [] [] t115217 = true := by
  dsimp only [t115217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155330_ok,t155331_ok,t155332_ok,t155333_ok]
  decide +kernel
def t115216 : CertTree := (.branch false t155326 [(2,t155327),(4,t155328),(8,t155329)])
theorem t115216_ok : checkTreeNode 12 85 11 [4,1,0,10,0,7,9,3,0,6,2] [] [] t115216 = true := by
  dsimp only [t115216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155326_ok,t155327_ok,t155328_ok,t155329_ok]
  decide +kernel
def t115215 : CertTree := (.dual 10000 [(909,p 0x2e5a5025271e58841842082102),(909,p 0x1725281a2108),(4546,p 0x162108)] [])
theorem t115215_ok : checkTreeNode 12 85 11 [4,1,10,0,0,7,9,3,0,6,2] [] [] t115215 = true := by
  decide +kernel
def t115214 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t115214_ok : checkTreeNode 12 85 11 [4,1,0,0,0,7,9,3,0,6,2] [10] [] t115214 = true := by
  decide +kernel
def t115213 : CertTree := (.conflictDup 4 6 8 10)
theorem t115213_ok : checkTreeNode 12 85 11 [4,1,0,0,9,7,0,3,10,6,2] [] [] t115213 = true := by
  decide +kernel
def t115212 : CertTree := (.branch false t155322 [(2,t155323),(3,t155324),(8,t155325)])
theorem t115212_ok : checkTreeNode 12 85 11 [4,1,0,0,9,7,10,3,0,6,2] [] [] t115212 = true := by
  dsimp only [t115212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155322_ok,t155323_ok,t155324_ok,t155325_ok]
  decide +kernel
def t115211 : CertTree := (.branch false t155318 [(2,t155319),(6,t155320),(8,t155321)])
theorem t115211_ok : checkTreeNode 12 85 11 [4,1,0,10,9,7,0,3,0,6,2] [] [] t115211 = true := by
  dsimp only [t115211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155318_ok,t155319_ok,t155320_ok,t155321_ok]
  decide +kernel
def t115210 : CertTree := (.advance 1 3 t155317)
theorem t115210_ok : checkTreeNode 12 85 11 [4,1,10,0,9,7,0,3,0,6,2] [] [] t115210 = true := by
  dsimp only [t115210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155317_ok]
  decide +kernel
def t115209 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t115209_ok : checkTreeNode 12 85 11 [4,1,0,0,9,7,0,3,0,6,2] [10] [] t115209 = true := by
  decide +kernel
def t115208 : CertTree := (.dual 5 [(1,p 0x1320e61a314824418818c2)] [])
theorem t115208_ok : checkTreeNode 12 85 11 [4,1,0,9,0,7,0,3,10,6,2] [] [] t115208 = true := by
  decide +kernel
def t115207 : CertTree := (.branch false t155313 [(2,t155314),(4,t155315),(8,t155316)])
theorem t115207_ok : checkTreeNode 12 85 11 [4,1,0,9,0,7,10,3,0,6,2] [] [] t115207 = true := by
  dsimp only [t115207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155313_ok,t155314_ok,t155315_ok,t155316_ok]
  decide +kernel
def t115206 : CertTree := (.branch false t155309 [(2,t155310),(6,t155311),(8,t155312)])
theorem t115206_ok : checkTreeNode 12 85 11 [4,1,0,9,10,7,0,3,0,6,2] [] [] t115206 = true := by
  dsimp only [t115206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155309_ok,t155310_ok,t155311_ok,t155312_ok]
  decide +kernel
def t115205 : CertTree := (.advance 1 3 t155308)
theorem t115205_ok : checkTreeNode 12 85 11 [4,1,10,9,0,7,0,3,0,6,2] [] [] t115205 = true := by
  dsimp only [t115205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155308_ok]
  decide +kernel
def t115204 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t115204_ok : checkTreeNode 12 85 11 [4,1,0,9,0,7,0,3,0,6,2] [10] [] t115204 = true := by
  decide +kernel
def t115203 : CertTree := (.branch false t155303 [(3,t155304),(4,t155305),(6,t155306),(8,t155307)])
theorem t115203_ok : checkTreeNode 12 85 11 [4,1,9,0,0,7,0,3,0,6,2] [] [] t115203 = true := by
  dsimp only [t115203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155303_ok,t155304_ok,t155305_ok,t155306_ok,t155307_ok]
  decide +kernel
def t115202 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t115202_ok : checkTreeNode 12 85 11 [4,1,0,0,7,0,9,3,10,6,2] [] [] t115202 = true := by
  decide +kernel
def t115201 : CertTree := (.branch false t155299 [(2,t155300),(3,t155301),(8,t155302)])
theorem t115201_ok : checkTreeNode 12 85 11 [4,1,0,0,7,10,9,3,0,6,2] [] [] t115201 = true := by
  dsimp only [t115201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155299_ok,t155300_ok,t155301_ok,t155302_ok]
  decide +kernel
def t115200 : CertTree := (.branch false t155295 [(2,t155296),(5,t155297),(8,t155298)])
theorem t115200_ok : checkTreeNode 12 85 11 [4,1,0,10,7,0,9,3,0,6,2] [] [] t115200 = true := by
  dsimp only [t115200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155295_ok,t155296_ok,t155297_ok,t155298_ok]
  decide +kernel
def t115199 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t115199_ok : checkTreeNode 12 85 11 [4,1,10,0,7,0,9,3,0,6,2] [] [] t115199 = true := by
  decide +kernel
def t115198 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t115198_ok : checkTreeNode 12 85 11 [4,1,0,0,7,0,9,3,0,6,2] [10] [] t115198 = true := by
  decide +kernel
def t115197 : CertTree := (.conflictDup 4 6 8 10)
theorem t115197_ok : checkTreeNode 12 85 11 [4,1,0,0,7,9,0,3,10,6,2] [] [] t115197 = true := by
  decide +kernel
def t115196 : CertTree := (.branch false t155291 [(2,t155292),(3,t155293),(8,t155294)])
theorem t115196_ok : checkTreeNode 12 85 11 [4,1,0,0,7,9,10,3,0,6,2] [] [] t115196 = true := by
  dsimp only [t115196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155291_ok,t155292_ok,t155293_ok,t155294_ok]
  decide +kernel
def t115195 : CertTree := (.branch false t155287 [(2,t155288),(6,t155289),(8,t155290)])
theorem t115195_ok : checkTreeNode 12 85 11 [4,1,0,10,7,9,0,3,0,6,2] [] [] t115195 = true := by
  dsimp only [t115195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155287_ok,t155288_ok,t155289_ok,t155290_ok]
  decide +kernel
def t115194 : CertTree := (.advance 1 3 t155286)
theorem t115194_ok : checkTreeNode 12 85 11 [4,1,10,0,7,9,0,3,0,6,2] [] [] t115194 = true := by
  dsimp only [t115194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155286_ok]
  decide +kernel
def t115193 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t115193_ok : checkTreeNode 12 85 11 [4,1,0,0,7,9,0,3,0,6,2] [10] [] t115193 = true := by
  decide +kernel
def t115192 : CertTree := (.conflictDup 3 5 8 10)
theorem t115192_ok : checkTreeNode 12 85 11 [4,1,0,9,7,0,0,3,10,6,2] [] [] t115192 = true := by
  decide +kernel
def t115191 : CertTree := (.branch false t155282 [(2,t155283),(5,t155284),(8,t155285)])
theorem t115191_ok : checkTreeNode 12 85 11 [4,1,0,9,7,0,10,3,0,6,2] [] [] t115191 = true := by
  dsimp only [t115191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155282_ok,t155283_ok,t155284_ok,t155285_ok]
  decide +kernel
def t115190 : CertTree := (.branch false t155278 [(2,t155279),(6,t155280),(8,t155281)])
theorem t115190_ok : checkTreeNode 12 85 11 [4,1,0,9,7,10,0,3,0,6,2] [] [] t115190 = true := by
  dsimp only [t115190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155278_ok,t155279_ok,t155280_ok,t155281_ok]
  decide +kernel
def t115189 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t115189_ok : checkTreeNode 12 85 11 [4,1,10,9,7,0,0,3,0,6,2] [] [] t115189 = true := by
  decide +kernel
def t115188 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t115188_ok : checkTreeNode 12 85 11 [4,1,0,9,7,0,0,3,0,6,2] [10] [] t115188 = true := by
  decide +kernel
def t115187 : CertTree := (.branch false t155273 [(3,t155274),(5,t155275),(6,t155276),(8,t155277)])
theorem t115187_ok : checkTreeNode 12 85 11 [4,1,9,0,7,0,0,3,0,6,2] [] [] t115187 = true := by
  dsimp only [t115187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155273_ok,t155274_ok,t155275_ok,t155276_ok,t155277_ok]
  decide +kernel
def t115186 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t115186_ok : checkTreeNode 12 85 11 [4,1,0,7,0,0,9,3,10,6,2] [] [] t115186 = true := by
  decide +kernel
def t115185 : CertTree := (.branch false t155269 [(2,t155270),(4,t155271),(8,t155272)])
theorem t115185_ok : checkTreeNode 12 85 11 [4,1,0,7,0,10,9,3,0,6,2] [] [] t115185 = true := by
  dsimp only [t115185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155269_ok,t155270_ok,t155271_ok,t155272_ok]
  decide +kernel
def t115184 : CertTree := (.branch false t155265 [(2,t155266),(5,t155267),(8,t155268)])
theorem t115184_ok : checkTreeNode 12 85 11 [4,1,0,7,10,0,9,3,0,6,2] [] [] t115184 = true := by
  dsimp only [t115184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155265_ok,t155266_ok,t155267_ok,t155268_ok]
  decide +kernel
def t115183 : CertTree := (.dual 4 [(1,p 0x5c94a07962948),(2,p 0x1a294a)] [])
theorem t115183_ok : checkTreeNode 12 85 11 [4,1,10,7,0,0,9,3,0,6,2] [] [] t115183 = true := by
  decide +kernel
def t115182 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t115182_ok : checkTreeNode 12 85 11 [4,1,0,7,0,0,9,3,0,6,2] [10] [] t115182 = true := by
  decide +kernel
def t115181 : CertTree := (.dual 5 [(1,p 0x1320e61a314824418818c2)] [])
theorem t115181_ok : checkTreeNode 12 85 11 [4,1,0,7,0,9,0,3,10,6,2] [] [] t115181 = true := by
  decide +kernel
def t115180 : CertTree := (.branch false t155261 [(2,t155262),(4,t155263),(8,t155264)])
theorem t115180_ok : checkTreeNode 12 85 11 [4,1,0,7,0,9,10,3,0,6,2] [] [] t115180 = true := by
  dsimp only [t115180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155261_ok,t155262_ok,t155263_ok,t155264_ok]
  decide +kernel
def t115179 : CertTree := (.branch false t155257 [(2,t155258),(6,t155259),(8,t155260)])
theorem t115179_ok : checkTreeNode 12 85 11 [4,1,0,7,10,9,0,3,0,6,2] [] [] t115179 = true := by
  dsimp only [t115179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155257_ok,t155258_ok,t155259_ok,t155260_ok]
  decide +kernel
def t115178 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839868c520528c2944),(3333,p 0x39ce)] [])
theorem t115178_ok : checkTreeNode 12 85 11 [4,1,10,7,0,9,0,3,0,6,2] [] [] t115178 = true := by
  decide +kernel
def t115177 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t115177_ok : checkTreeNode 12 85 11 [4,1,0,7,0,9,0,3,0,6,2] [10] [] t115177 = true := by
  decide +kernel
def t115176 : CertTree := (.conflictDup 3 5 8 10)
theorem t115176_ok : checkTreeNode 12 85 11 [4,1,0,7,9,0,0,3,10,6,2] [] [] t115176 = true := by
  decide +kernel
def t115175 : CertTree := (.branch false t155253 [(2,t155254),(5,t155255),(8,t155256)])
theorem t115175_ok : checkTreeNode 12 85 11 [4,1,0,7,9,0,10,3,0,6,2] [] [] t115175 = true := by
  dsimp only [t115175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155253_ok,t155254_ok,t155255_ok,t155256_ok]
  decide +kernel
def t115174 : CertTree := (.branch false t155249 [(2,t155250),(6,t155251),(8,t155252)])
theorem t115174_ok : checkTreeNode 12 85 11 [4,1,0,7,9,10,0,3,0,6,2] [] [] t115174 = true := by
  dsimp only [t115174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155249_ok,t155250_ok,t155251_ok,t155252_ok]
  decide +kernel
def t115173 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t115173_ok : checkTreeNode 12 85 11 [4,1,10,7,9,0,0,3,0,6,2] [] [] t115173 = true := by
  decide +kernel
def t115172 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t115172_ok : checkTreeNode 12 85 11 [4,1,0,7,9,0,0,3,0,6,2] [10] [] t115172 = true := by
  decide +kernel
def t75978 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t75978_ok : checkTreeNode 12 85 10 [4,1,0,0,0,7,0,3,9,6,2] [] [] t75978 = true := by
  decide +kernel
def t75977 : CertTree := (.branch false t115214 [(2,t115215),(3,t115216),(4,t115217),(8,t115218)])
theorem t75977_ok : checkTreeNode 12 85 10 [4,1,0,0,0,7,9,3,0,6,2] [] [] t75977 = true := by
  dsimp only [t75977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115214_ok,t115215_ok,t115216_ok,t115217_ok,t115218_ok]
  decide +kernel
def t75976 : CertTree := (.branch false t115209 [(2,t115210),(3,t115211),(6,t115212),(8,t115213)])
theorem t75976_ok : checkTreeNode 12 85 10 [4,1,0,0,9,7,0,3,0,6,2] [] [] t75976 = true := by
  dsimp only [t75976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115209_ok,t115210_ok,t115211_ok,t115212_ok,t115213_ok]
  decide +kernel
def t75975 : CertTree := (.branch false t115204 [(2,t115205),(4,t115206),(6,t115207),(8,t115208)])
theorem t75975_ok : checkTreeNode 12 85 10 [4,1,0,9,0,7,0,3,0,6,2] [] [] t75975 = true := by
  dsimp only [t75975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115204_ok,t115205_ok,t115206_ok,t115207_ok,t115208_ok]
  decide +kernel
def t75974 : CertTree := (.advance 1 3 t115203)
theorem t75974_ok : checkTreeNode 12 85 10 [4,1,9,0,0,7,0,3,0,6,2] [] [] t75974 = true := by
  dsimp only [t75974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115203_ok]
  decide +kernel
def t75973 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t75973_ok : checkTreeNode 12 85 10 [4,1,0,0,0,7,0,3,0,6,2] [9] [] t75973 = true := by
  decide +kernel
def t75972 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t75972_ok : checkTreeNode 12 85 10 [4,1,0,0,7,0,0,3,9,6,2] [] [] t75972 = true := by
  decide +kernel
def t75971 : CertTree := (.branch false t115198 [(2,t115199),(3,t115200),(5,t115201),(8,t115202)])
theorem t75971_ok : checkTreeNode 12 85 10 [4,1,0,0,7,0,9,3,0,6,2] [] [] t75971 = true := by
  dsimp only [t75971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115198_ok,t115199_ok,t115200_ok,t115201_ok,t115202_ok]
  decide +kernel
def t75970 : CertTree := (.branch false t115193 [(2,t115194),(3,t115195),(6,t115196),(8,t115197)])
theorem t75970_ok : checkTreeNode 12 85 10 [4,1,0,0,7,9,0,3,0,6,2] [] [] t75970 = true := by
  dsimp only [t75970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115193_ok,t115194_ok,t115195_ok,t115196_ok,t115197_ok]
  decide +kernel
def t75969 : CertTree := (.branch false t115188 [(2,t115189),(5,t115190),(6,t115191),(8,t115192)])
theorem t75969_ok : checkTreeNode 12 85 10 [4,1,0,9,7,0,0,3,0,6,2] [] [] t75969 = true := by
  dsimp only [t75969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115188_ok,t115189_ok,t115190_ok,t115191_ok,t115192_ok]
  decide +kernel
def t75968 : CertTree := (.advance 1 3 t115187)
theorem t75968_ok : checkTreeNode 12 85 10 [4,1,9,0,7,0,0,3,0,6,2] [] [] t75968 = true := by
  dsimp only [t75968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115187_ok]
  decide +kernel
def t75967 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t75967_ok : checkTreeNode 12 85 10 [4,1,0,0,7,0,0,3,0,6,2] [9] [] t75967 = true := by
  decide +kernel
def t75966 : CertTree := (.dual 3 [(1,p 0x2279a29481c318818c2)] [])
theorem t75966_ok : checkTreeNode 12 85 10 [4,1,0,7,0,0,0,3,9,6,2] [] [] t75966 = true := by
  decide +kernel
def t75965 : CertTree := (.branch false t115182 [(2,t115183),(4,t115184),(5,t115185),(8,t115186)])
theorem t75965_ok : checkTreeNode 12 85 10 [4,1,0,7,0,0,9,3,0,6,2] [] [] t75965 = true := by
  dsimp only [t75965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115182_ok,t115183_ok,t115184_ok,t115185_ok,t115186_ok]
  decide +kernel
def t75964 : CertTree := (.branch false t115177 [(2,t115178),(4,t115179),(6,t115180),(8,t115181)])
theorem t75964_ok : checkTreeNode 12 85 10 [4,1,0,7,0,9,0,3,0,6,2] [] [] t75964 = true := by
  dsimp only [t75964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115177_ok,t115178_ok,t115179_ok,t115180_ok,t115181_ok]
  decide +kernel
def t75963 : CertTree := (.branch false t115172 [(2,t115173),(5,t115174),(6,t115175),(8,t115176)])
theorem t75963_ok : checkTreeNode 12 85 10 [4,1,0,7,9,0,0,3,0,6,2] [] [] t75963 = true := by
  dsimp only [t75963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115172_ok,t115173_ok,t115174_ok,t115175_ok,t115176_ok]
  decide +kernel
def t75962 : CertTree := (.dual 10003 [(1429,p 0x2e5a504d13c62902946),(1428,p 0x79a294a)] [])
theorem t75962_ok : checkTreeNode 12 85 10 [4,1,9,7,0,0,0,3,0,6,2] [] [] t75962 = true := by
  decide +kernel
def t75961 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t75961_ok : checkTreeNode 12 85 10 [4,1,0,7,0,0,0,3,0,6,2] [9] [] t75961 = true := by
  decide +kernel
def t40983 : CertTree := (.branch false t75973 [(2,t75974),(3,t75975),(4,t75976),(6,t75977),(8,t75978)])
theorem t40983_ok : checkTreeNode 12 85 9 [4,1,0,0,0,7,0,3,0,6,2] [] [] t40983 = true := by
  dsimp only [t40983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75973_ok,t75974_ok,t75975_ok,t75976_ok,t75977_ok,t75978_ok]
  decide +kernel
def t40982 : CertTree := (.branch false t75967 [(2,t75968),(3,t75969),(5,t75970),(6,t75971),(8,t75972)])
theorem t40982_ok : checkTreeNode 12 85 9 [4,1,0,0,7,0,0,3,0,6,2] [] [] t40982 = true := by
  dsimp only [t40982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75967_ok,t75968_ok,t75969_ok,t75970_ok,t75971_ok,t75972_ok]
  decide +kernel
def t40981 : CertTree := (.branch false t75961 [(2,t75962),(4,t75963),(5,t75964),(6,t75965),(8,t75966)])
theorem t40981_ok : checkTreeNode 12 85 9 [4,1,0,7,0,0,0,3,0,6,2] [] [] t40981 = true := by
  dsimp only [t40981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75961_ok,t75962_ok,t75963_ok,t75964_ok,t75965_ok,t75966_ok]
  decide +kernel
def t20122 : CertTree := (.advance 9 11 t40983)
theorem t20122_ok : checkTreeNode 12 85 8 [4,1,0,0,0,7,0,3,0,6,2] [] [] t20122 = true := by
  dsimp only [t20122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40983_ok]
  decide +kernel
def t20121 : CertTree := (.advance 9 11 t40982)
theorem t20121_ok : checkTreeNode 12 85 8 [4,1,0,0,7,0,0,3,0,6,2] [] [] t20121 = true := by
  dsimp only [t20121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40982_ok]
  decide +kernel
def t20120 : CertTree := (.advance 9 11 t40981)
theorem t20120_ok : checkTreeNode 12 85 8 [4,1,0,7,0,0,0,3,0,6,2] [] [] t20120 = true := by
  dsimp only [t20120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40981_ok]
  decide +kernel
end Pure12L85
