import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209863 : CertTree := (.conflictDup 2 4 8 11)
theorem t209863_ok : checkTreeNode 12 85 16 [1,6,11,9,10,4,8,13,15,3,2] [] [] t209863 = true := by
  decide +kernel
def t209862 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209862_ok : checkTreeNode 12 85 16 [1,6,11,9,10,4,8,13,0,3,2] [15] [] t209862 = true := by
  decide +kernel
def t209861 : CertTree := (.conflictDup 2 4 7 9)
theorem t209861_ok : checkTreeNode 12 85 16 [1,6,15,10,8,4,9,11,14,3,2] [] [] t209861 = true := by
  decide +kernel
def t209860 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209860_ok : checkTreeNode 12 85 16 [1,6,0,10,8,4,9,11,14,3,2] [15] [] t209860 = true := by
  decide +kernel
def t206723 : CertTree := (.conflictDup 3 5 8 11)
theorem t206723_ok : checkTreeNode 12 85 15 [1,6,11,10,9,4,12,8,14,3,2] [] [] t206723 = true := by
  decide +kernel
def t206722 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t206722_ok : checkTreeNode 12 85 15 [1,6,11,10,9,4,12,8,0,3,2] [14] [] t206722 = true := by
  decide +kernel
def t206721 : CertTree := (.conflictDup 6 8 8 11)
theorem t206721_ok : checkTreeNode 12 85 15 [1,6,10,12,9,4,11,8,14,3,2] [] [] t206721 = true := by
  decide +kernel
def t206720 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t206720_ok : checkTreeNode 12 85 15 [1,6,10,12,9,4,11,8,0,3,2] [14] [] t206720 = true := by
  decide +kernel
def t206719 : CertTree := (.conflictDup 3 6 7 9)
theorem t206719_ok : checkTreeNode 12 85 15 [1,6,0,11,9,4,8,10,14,3,2] [] [] t206719 = true := by
  decide +kernel
def t206718 : CertTree := (.conflictDup 1 4 4 8)
theorem t206718_ok : checkTreeNode 12 85 15 [1,6,14,11,9,4,8,10,0,3,2] [] [] t206718 = true := by
  decide +kernel
def t206717 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206717_ok : checkTreeNode 12 85 15 [1,6,0,11,9,4,8,10,0,3,2] [14] [] t206717 = true := by
  decide +kernel
def t206716 : CertTree := (.conflictDup 6 8 8 11)
theorem t206716_ok : checkTreeNode 12 85 15 [1,6,10,0,9,4,8,11,14,3,2] [] [] t206716 = true := by
  decide +kernel
def t206715 : CertTree := (.conflictDup 3 5 5 8)
theorem t206715_ok : checkTreeNode 12 85 15 [1,6,10,14,9,4,8,11,0,3,2] [] [] t206715 = true := by
  decide +kernel
def t206714 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206714_ok : checkTreeNode 12 85 15 [1,6,10,0,9,4,8,11,0,3,2] [14] [] t206714 = true := by
  decide +kernel
def t206713 : CertTree := (.conflictDup 4 7 7 11)
theorem t206713_ok : checkTreeNode 12 85 15 [1,6,0,9,14,4,8,11,10,3,2] [] [] t206713 = true := by
  decide +kernel
def t206712 : CertTree := (.conflictDup 0 3 7 9)
theorem t206712_ok : checkTreeNode 12 85 15 [1,6,14,9,0,4,8,11,10,3,2] [] [] t206712 = true := by
  decide +kernel
def t206711 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t206711_ok : checkTreeNode 12 85 15 [1,6,0,9,0,4,8,11,10,3,2] [14] [] t206711 = true := by
  decide +kernel
def t206710 : CertTree := (.conflictDup 0 4 7 10)
theorem t206710_ok : checkTreeNode 12 85 15 [1,6,11,9,0,4,8,14,10,3,2] [] [] t206710 = true := by
  decide +kernel
def t206709 : CertTree := (.conflictDup 1 4 4 7)
theorem t206709_ok : checkTreeNode 12 85 15 [1,6,11,9,14,4,8,0,10,3,2] [] [] t206709 = true := by
  decide +kernel
def t206708 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t206708_ok : checkTreeNode 12 85 15 [1,6,11,9,0,4,8,0,10,3,2] [14] [] t206708 = true := by
  decide +kernel
def t206707 : CertTree := (.branch false t209862 [(8,t209863)])
theorem t206707_ok : checkTreeNode 12 85 15 [1,6,11,9,10,4,8,13,0,3,2] [] [] t206707 = true := by
  dsimp only [t206707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209862_ok,t209863_ok]
  decide +kernel
def t206706 : CertTree := (.conflictDup 4 6 8 10)
theorem t206706_ok : checkTreeNode 12 85 15 [1,6,9,11,13,4,8,10,14,3,2] [] [] t206706 = true := by
  decide +kernel
def t206705 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t206705_ok : checkTreeNode 12 85 15 [1,6,9,11,13,4,8,10,0,3,2] [14] [] t206705 = true := by
  decide +kernel
def t206704 : CertTree := (.conflictDup 0 3 5 7)
theorem t206704_ok : checkTreeNode 12 85 15 [1,6,11,0,8,4,14,9,10,3,2] [] [] t206704 = true := by
  decide +kernel
def t206703 : CertTree := (.conflictDup 3 5 7 10)
theorem t206703_ok : checkTreeNode 12 85 15 [1,6,11,14,8,4,0,9,10,3,2] [] [] t206703 = true := by
  decide +kernel
def t206702 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t206702_ok : checkTreeNode 12 85 15 [1,6,11,0,8,4,0,9,10,3,2] [14] [] t206702 = true := by
  decide +kernel
def t206701 : CertTree := (.conflictDup 6 8 8 11)
theorem t206701_ok : checkTreeNode 12 85 15 [1,6,11,0,8,4,9,10,14,3,2] [] [] t206701 = true := by
  decide +kernel
def t206700 : CertTree := (.conflictDup 1 4 4 8)
theorem t206700_ok : checkTreeNode 12 85 15 [1,6,11,14,8,4,9,10,0,3,2] [] [] t206700 = true := by
  decide +kernel
def t206699 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206699_ok : checkTreeNode 12 85 15 [1,6,11,0,8,4,9,10,0,3,2] [14] [] t206699 = true := by
  decide +kernel
def t206698 : CertTree := (.branch false t209860 [(2,t209861)])
theorem t206698_ok : checkTreeNode 12 85 15 [1,6,0,10,8,4,9,11,14,3,2] [] [] t206698 = true := by
  dsimp only [t206698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209860_ok,t209861_ok]
  decide +kernel
def t206697 : CertTree := (.conflictDup 1 3 6 8)
theorem t206697_ok : checkTreeNode 12 85 15 [1,6,14,10,8,4,9,11,0,3,2] [] [] t206697 = true := by
  decide +kernel
def t206696 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206696_ok : checkTreeNode 12 85 15 [1,6,0,10,8,4,9,11,0,3,2] [14] [] t206696 = true := by
  decide +kernel
def t206695 : CertTree := (.conflictDup 0 3 8 10)
theorem t206695_ok : checkTreeNode 12 85 15 [1,6,10,0,8,4,9,11,14,3,2] [] [] t206695 = true := by
  decide +kernel
def t206694 : CertTree := (.conflictDup 2 4 5 8)
theorem t206694_ok : checkTreeNode 12 85 15 [1,6,10,14,8,4,9,11,0,3,2] [] [] t206694 = true := by
  decide +kernel
def t206693 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206693_ok : checkTreeNode 12 85 15 [1,6,10,0,8,4,9,11,0,3,2] [14] [] t206693 = true := by
  decide +kernel
def t197691 : CertTree := (.conflictDup 4 6 7 9)
theorem t197691_ok : checkTreeNode 12 85 14 [1,6,0,10,13,4,11,8,9,3,2] [] [] t197691 = true := by
  decide +kernel
def t197690 : CertTree := (.conflictDup 0 3 7 10)
theorem t197690_ok : checkTreeNode 12 85 14 [1,6,13,10,0,4,11,8,9,3,2] [] [] t197690 = true := by
  decide +kernel
def t197689 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t197689_ok : checkTreeNode 12 85 14 [1,6,0,10,0,4,11,8,9,3,2] [13] [] t197689 = true := by
  decide +kernel
def t197688 : CertTree := (.conflictDup 5 7 7 9)
theorem t197688_ok : checkTreeNode 12 85 14 [1,6,0,10,11,4,13,8,9,3,2] [] [] t197688 = true := by
  decide +kernel
def t197687 : CertTree := (.conflictDup 0 3 7 10)
theorem t197687_ok : checkTreeNode 12 85 14 [1,6,13,10,11,4,0,8,9,3,2] [] [] t197687 = true := by
  decide +kernel
def t197686 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t197686_ok : checkTreeNode 12 85 14 [1,6,0,10,11,4,0,8,9,3,2] [13] [] t197686 = true := by
  decide +kernel
def t197685 : CertTree := (.branch false t206722 [(8,t206723)])
theorem t197685_ok : checkTreeNode 12 85 14 [1,6,11,10,9,4,12,8,0,3,2] [] [] t197685 = true := by
  dsimp only [t197685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206722_ok,t206723_ok]
  decide +kernel
def t197684 : CertTree := (.branch false t206720 [(8,t206721)])
theorem t197684_ok : checkTreeNode 12 85 14 [1,6,10,12,9,4,11,8,0,3,2] [] [] t197684 = true := by
  dsimp only [t197684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206720_ok,t206721_ok]
  decide +kernel
def t197683 : CertTree := (.conflictDup 4 7 7 11)
theorem t197683_ok : checkTreeNode 12 85 14 [1,6,0,10,13,4,8,9,11,3,2] [] [] t197683 = true := by
  decide +kernel
def t197682 : CertTree := (.conflictDup 2 4 7 10)
theorem t197682_ok : checkTreeNode 12 85 14 [1,6,13,10,0,4,8,9,11,3,2] [] [] t197682 = true := by
  decide +kernel
def t197681 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t197681_ok : checkTreeNode 12 85 14 [1,6,0,10,0,4,8,9,11,3,2] [13] [] t197681 = true := by
  decide +kernel
def t197680 : CertTree := (.branch false t206717 [(2,t206718),(8,t206719)])
theorem t197680_ok : checkTreeNode 12 85 14 [1,6,0,11,9,4,8,10,0,3,2] [] [] t197680 = true := by
  dsimp only [t197680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206717_ok,t206718_ok,t206719_ok]
  decide +kernel
def t197679 : CertTree := (.branch false t206714 [(3,t206715),(8,t206716)])
theorem t197679_ok : checkTreeNode 12 85 14 [1,6,10,0,9,4,8,11,0,3,2] [] [] t197679 = true := by
  dsimp only [t197679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206714_ok,t206715_ok,t206716_ok]
  decide +kernel
def t197678 : CertTree := (.branch false t206711 [(2,t206712),(4,t206713)])
theorem t197678_ok : checkTreeNode 12 85 14 [1,6,0,9,0,4,8,11,10,3,2] [] [] t197678 = true := by
  dsimp only [t197678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206711_ok,t206712_ok,t206713_ok]
  decide +kernel
def t197677 : CertTree := (.branch false t206708 [(4,t206709),(7,t206710)])
theorem t197677_ok : checkTreeNode 12 85 14 [1,6,11,9,0,4,8,0,10,3,2] [] [] t197677 = true := by
  dsimp only [t197677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206708_ok,t206709_ok,t206710_ok]
  decide +kernel
def t197676 : CertTree := (.conflictDup 3 6 7 11)
theorem t197676_ok : checkTreeNode 12 85 14 [1,6,0,9,13,4,8,10,11,3,2] [] [] t197676 = true := by
  decide +kernel
def t197675 : CertTree := (.conflictDup 0 4 6 9)
theorem t197675_ok : checkTreeNode 12 85 14 [1,6,13,9,0,4,8,10,11,3,2] [] [] t197675 = true := by
  decide +kernel
def t197674 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t197674_ok : checkTreeNode 12 85 14 [1,6,0,9,0,4,8,10,11,3,2] [13] [] t197674 = true := by
  decide +kernel
def t197673 : CertTree := (.conflictDup 6 8 8 11)
theorem t197673_ok : checkTreeNode 12 85 14 [1,6,0,9,11,4,8,10,13,3,2] [] [] t197673 = true := by
  decide +kernel
def t197672 : CertTree := (.conflictDup 2 4 5 8)
theorem t197672_ok : checkTreeNode 12 85 14 [1,6,13,9,11,4,8,10,0,3,2] [] [] t197672 = true := by
  decide +kernel
def t197671 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197671_ok : checkTreeNode 12 85 14 [1,6,0,9,11,4,8,10,0,3,2] [13] [] t197671 = true := by
  decide +kernel
def t197670 : CertTree := (.conflictDup 0 3 8 11)
theorem t197670_ok : checkTreeNode 12 85 14 [1,6,11,9,10,4,8,0,13,3,2] [] [] t197670 = true := by
  decide +kernel
def t197669 : CertTree := (.advance 4 6 t206707)
theorem t197669_ok : checkTreeNode 12 85 14 [1,6,11,9,10,4,8,13,0,3,2] [] [] t197669 = true := by
  dsimp only [t197669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206707_ok]
  decide +kernel
def t197668 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t197668_ok : checkTreeNode 12 85 14 [1,6,11,9,10,4,8,0,0,3,2] [13] [] t197668 = true := by
  decide +kernel
def t197667 : CertTree := (.conflictDup 1 3 8 10)
theorem t197667_ok : checkTreeNode 12 85 14 [1,6,10,9,11,4,8,0,13,3,2] [] [] t197667 = true := by
  decide +kernel
def t197666 : CertTree := (.conflictDup 1 4 5 8)
theorem t197666_ok : checkTreeNode 12 85 14 [1,6,10,9,11,4,8,13,0,3,2] [] [] t197666 = true := by
  decide +kernel
def t197665 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t197665_ok : checkTreeNode 12 85 14 [1,6,10,9,11,4,8,0,0,3,2] [13] [] t197665 = true := by
  decide +kernel
def t197664 : CertTree := (.conflictDup 6 8 8 11)
theorem t197664_ok : checkTreeNode 12 85 14 [1,6,9,11,0,4,8,10,13,3,2] [] [] t197664 = true := by
  decide +kernel
def t197663 : CertTree := (.branch false t206705 [(8,t206706)])
theorem t197663_ok : checkTreeNode 12 85 14 [1,6,9,11,13,4,8,10,0,3,2] [] [] t197663 = true := by
  dsimp only [t197663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206705_ok,t206706_ok]
  decide +kernel
def t197662 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t197662_ok : checkTreeNode 12 85 14 [1,6,9,11,0,4,8,10,0,3,2] [13] [] t197662 = true := by
  decide +kernel
def t197661 : CertTree := (.conflictDup 0 3 8 10)
theorem t197661_ok : checkTreeNode 12 85 14 [1,6,9,0,10,4,8,11,13,3,2] [] [] t197661 = true := by
  decide +kernel
def t197660 : CertTree := (.conflictDup 3 5 5 8)
theorem t197660_ok : checkTreeNode 12 85 14 [1,6,9,13,10,4,8,11,0,3,2] [] [] t197660 = true := by
  decide +kernel
def t197659 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t197659_ok : checkTreeNode 12 85 14 [1,6,9,0,10,4,8,11,0,3,2] [13] [] t197659 = true := by
  decide +kernel
def t197658 : CertTree := (.conflictDup 0 3 8 10)
theorem t197658_ok : checkTreeNode 12 85 14 [1,6,9,11,10,4,8,0,13,3,2] [] [] t197658 = true := by
  decide +kernel
def t197657 : CertTree := (.conflictDup 3 5 6 8)
theorem t197657_ok : checkTreeNode 12 85 14 [1,6,9,11,10,4,8,13,0,3,2] [] [] t197657 = true := by
  decide +kernel
def t197656 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t197656_ok : checkTreeNode 12 85 14 [1,6,9,11,10,4,8,0,0,3,2] [13] [] t197656 = true := by
  decide +kernel
def t197655 : CertTree := (.branch false t206702 [(3,t206703),(6,t206704)])
theorem t197655_ok : checkTreeNode 12 85 14 [1,6,11,0,8,4,0,9,10,3,2] [] [] t197655 = true := by
  dsimp only [t197655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206702_ok,t206703_ok,t206704_ok]
  decide +kernel
def t197654 : CertTree := (.conflictDup 0 3 8 11)
theorem t197654_ok : checkTreeNode 12 85 14 [1,6,11,0,8,4,10,9,13,3,2] [] [] t197654 = true := by
  decide +kernel
def t197653 : CertTree := (.conflictDup 0 4 4 8)
theorem t197653_ok : checkTreeNode 12 85 14 [1,6,11,13,8,4,10,9,0,3,2] [] [] t197653 = true := by
  decide +kernel
def t197652 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t197652_ok : checkTreeNode 12 85 14 [1,6,11,0,8,4,10,9,0,3,2] [13] [] t197652 = true := by
  decide +kernel
def t197651 : CertTree := (.conflictDup 4 7 7 11)
theorem t197651_ok : checkTreeNode 12 85 14 [1,6,0,10,8,4,13,9,11,3,2] [] [] t197651 = true := by
  decide +kernel
def t197650 : CertTree := (.conflictDup 2 4 7 10)
theorem t197650_ok : checkTreeNode 12 85 14 [1,6,13,10,8,4,0,9,11,3,2] [] [] t197650 = true := by
  decide +kernel
def t197649 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t197649_ok : checkTreeNode 12 85 14 [1,6,0,10,8,4,0,9,11,3,2] [13] [] t197649 = true := by
  decide +kernel
def t197648 : CertTree := (.conflictDup 3 5 8 11)
theorem t197648_ok : checkTreeNode 12 85 14 [1,6,0,10,8,4,11,9,13,3,2] [] [] t197648 = true := by
  decide +kernel
def t197647 : CertTree := (.conflictDup 0 3 6 8)
theorem t197647_ok : checkTreeNode 12 85 14 [1,6,13,10,8,4,11,9,0,3,2] [] [] t197647 = true := by
  decide +kernel
def t197646 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197646_ok : checkTreeNode 12 85 14 [1,6,0,10,8,4,11,9,0,3,2] [13] [] t197646 = true := by
  decide +kernel
def t197645 : CertTree := (.conflictDup 1 3 8 10)
theorem t197645_ok : checkTreeNode 12 85 14 [1,6,10,0,8,4,11,9,13,3,2] [] [] t197645 = true := by
  decide +kernel
def t197644 : CertTree := (.conflictDup 2 4 4 7)
theorem t197644_ok : checkTreeNode 12 85 14 [1,6,10,13,8,4,11,9,0,3,2] [] [] t197644 = true := by
  decide +kernel
def t197643 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t197643_ok : checkTreeNode 12 85 14 [1,6,10,0,8,4,11,9,0,3,2] [13] [] t197643 = true := by
  decide +kernel
def t197642 : CertTree := (.conflictDup 1 3 8 10)
theorem t197642_ok : checkTreeNode 12 85 14 [1,6,10,11,8,4,0,9,13,3,2] [] [] t197642 = true := by
  decide +kernel
def t197641 : CertTree := (.conflictDup 0 3 5 7)
theorem t197641_ok : checkTreeNode 12 85 14 [1,6,10,11,8,4,13,9,0,3,2] [] [] t197641 = true := by
  decide +kernel
def t197640 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t197640_ok : checkTreeNode 12 85 14 [1,6,10,11,8,4,0,9,0,3,2] [13] [] t197640 = true := by
  decide +kernel
def t197639 : CertTree := (.branch false t206699 [(3,t206700),(8,t206701)])
theorem t197639_ok : checkTreeNode 12 85 14 [1,6,11,0,8,4,9,10,0,3,2] [] [] t197639 = true := by
  dsimp only [t197639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206699_ok,t206700_ok,t206701_ok]
  decide +kernel
def t197638 : CertTree := (.branch false t206696 [(2,t206697),(8,t206698)])
theorem t197638_ok : checkTreeNode 12 85 14 [1,6,0,10,8,4,9,11,0,3,2] [] [] t197638 = true := by
  dsimp only [t197638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206696_ok,t206697_ok,t206698_ok]
  decide +kernel
def t197637 : CertTree := (.branch false t206693 [(3,t206694),(8,t206695)])
theorem t197637_ok : checkTreeNode 12 85 14 [1,6,10,0,8,4,9,11,0,3,2] [] [] t197637 = true := by
  dsimp only [t197637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206693_ok,t206694_ok,t206695_ok]
  decide +kernel
def t197636 : CertTree := (.conflictDup 0 3 8 10)
theorem t197636_ok : checkTreeNode 12 85 14 [1,6,9,11,8,4,0,10,13,3,2] [] [] t197636 = true := by
  decide +kernel
def t197635 : CertTree := (.conflictDup 3 6 6 8)
theorem t197635_ok : checkTreeNode 12 85 14 [1,6,9,11,8,4,13,10,0,3,2] [] [] t197635 = true := by
  decide +kernel
def t197634 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t197634_ok : checkTreeNode 12 85 14 [1,6,9,11,8,4,0,10,0,3,2] [13] [] t197634 = true := by
  decide +kernel
def t197633 : CertTree := (.conflictDup 0 3 8 10)
theorem t197633_ok : checkTreeNode 12 85 14 [1,6,9,0,8,4,10,11,13,3,2] [] [] t197633 = true := by
  decide +kernel
def t197632 : CertTree := (.conflictDup 3 5 6 8)
theorem t197632_ok : checkTreeNode 12 85 14 [1,6,9,13,8,4,10,11,0,3,2] [] [] t197632 = true := by
  decide +kernel
def t197631 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t197631_ok : checkTreeNode 12 85 14 [1,6,9,0,8,4,10,11,0,3,2] [13] [] t197631 = true := by
  decide +kernel
def t197630 : CertTree := (.conflictDup 0 3 8 10)
theorem t197630_ok : checkTreeNode 12 85 14 [1,6,9,11,8,4,10,0,13,3,2] [] [] t197630 = true := by
  decide +kernel
def t197629 : CertTree := (.conflictDup 3 6 6 8)
theorem t197629_ok : checkTreeNode 12 85 14 [1,6,9,11,8,4,10,13,0,3,2] [] [] t197629 = true := by
  decide +kernel
def t197628 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t197628_ok : checkTreeNode 12 85 14 [1,6,9,11,8,4,10,0,0,3,2] [13] [] t197628 = true := by
  decide +kernel
def t197627 : CertTree := (.conflictDup 3 5 8 11)
theorem t197627_ok : checkTreeNode 12 85 14 [1,6,9,10,8,4,0,11,13,3,2] [] [] t197627 = true := by
  decide +kernel
def t197626 : CertTree := (.conflictDup 1 4 4 7)
theorem t197626_ok : checkTreeNode 12 85 14 [1,6,9,10,8,4,13,11,0,3,2] [] [] t197626 = true := by
  decide +kernel
def t197625 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t197625_ok : checkTreeNode 12 85 14 [1,6,9,10,8,4,0,11,0,3,2] [13] [] t197625 = true := by
  decide +kernel
def t178131 : CertTree := (.branch false t197689 [(2,t197690),(4,t197691)])
theorem t178131_ok : checkTreeNode 12 85 13 [1,6,0,10,0,4,11,8,9,3,2] [] [] t178131 = true := by
  dsimp only [t178131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197689_ok,t197690_ok,t197691_ok]
  decide +kernel
def t178130 : CertTree := (.branch false t197686 [(2,t197687),(6,t197688)])
theorem t178130_ok : checkTreeNode 12 85 13 [1,6,0,10,11,4,0,8,9,3,2] [] [] t178130 = true := by
  dsimp only [t178130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197686_ok,t197687_ok,t197688_ok]
  decide +kernel
def t178129 : CertTree := (.conflictDup 4 6 8 11)
theorem t178129_ok : checkTreeNode 12 85 13 [1,6,0,10,12,4,9,8,11,3,2] [] [] t178129 = true := by
  decide +kernel
def t178128 : CertTree := (.conflictDup 2 4 7 10)
theorem t178128_ok : checkTreeNode 12 85 13 [1,6,12,10,0,4,9,8,11,3,2] [] [] t178128 = true := by
  decide +kernel
def t178127 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t178127_ok : checkTreeNode 12 85 13 [1,6,0,10,0,4,9,8,11,3,2] [12] [] t178127 = true := by
  decide +kernel
def t178126 : CertTree := (.conflictDup 4 7 7 10)
theorem t178126_ok : checkTreeNode 12 85 13 [1,6,0,11,9,4,10,8,12,3,2] [] [] t178126 = true := by
  decide +kernel
def t178125 : CertTree := (.conflictDup 1 3 6 8)
theorem t178125_ok : checkTreeNode 12 85 13 [1,6,12,11,9,4,10,8,0,3,2] [] [] t178125 = true := by
  decide +kernel
def t178124 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178124_ok : checkTreeNode 12 85 13 [1,6,0,11,9,4,10,8,0,3,2] [12] [] t178124 = true := by
  decide +kernel
def t178123 : CertTree := (.conflictDup 1 3 8 11)
theorem t178123_ok : checkTreeNode 12 85 13 [1,6,11,10,9,4,0,8,12,3,2] [] [] t178123 = true := by
  decide +kernel
def t178122 : CertTree := (.advance 4 6 t197685)
theorem t178122_ok : checkTreeNode 12 85 13 [1,6,11,10,9,4,12,8,0,3,2] [] [] t178122 = true := by
  dsimp only [t178122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197685_ok]
  decide +kernel
def t178121 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t178121_ok : checkTreeNode 12 85 13 [1,6,11,10,9,4,0,8,0,3,2] [12] [] t178121 = true := by
  decide +kernel
def t178120 : CertTree := (.conflictDup 0 3 8 11)
theorem t178120_ok : checkTreeNode 12 85 13 [1,6,10,0,9,4,11,8,12,3,2] [] [] t178120 = true := by
  decide +kernel
def t178119 : CertTree := (.advance 4 6 t197684)
theorem t178119_ok : checkTreeNode 12 85 13 [1,6,10,12,9,4,11,8,0,3,2] [] [] t178119 = true := by
  dsimp only [t178119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197684_ok]
  decide +kernel
def t178118 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t178118_ok : checkTreeNode 12 85 13 [1,6,10,0,9,4,11,8,0,3,2] [12] [] t178118 = true := by
  decide +kernel
def t178117 : CertTree := (.conflictDup 0 3 8 11)
theorem t178117_ok : checkTreeNode 12 85 13 [1,6,10,11,9,4,0,8,12,3,2] [] [] t178117 = true := by
  decide +kernel
def t178116 : CertTree := (.conflictDup 3 5 6 8)
theorem t178116_ok : checkTreeNode 12 85 13 [1,6,10,11,9,4,12,8,0,3,2] [] [] t178116 = true := by
  decide +kernel
def t178115 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t178115_ok : checkTreeNode 12 85 13 [1,6,10,11,9,4,0,8,0,3,2] [12] [] t178115 = true := by
  decide +kernel
def t178114 : CertTree := (.conflictDup 4 6 8 10)
theorem t178114_ok : checkTreeNode 12 85 13 [1,6,0,9,11,4,10,8,12,3,2] [] [] t178114 = true := by
  decide +kernel
def t178113 : CertTree := (.conflictDup 1 3 6 8)
theorem t178113_ok : checkTreeNode 12 85 13 [1,6,12,9,11,4,10,8,0,3,2] [] [] t178113 = true := by
  decide +kernel
def t178112 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178112_ok : checkTreeNode 12 85 13 [1,6,0,9,11,4,10,8,0,3,2] [12] [] t178112 = true := by
  decide +kernel
def t178111 : CertTree := (.conflictDup 1 3 8 11)
theorem t178111_ok : checkTreeNode 12 85 13 [1,6,11,9,10,4,0,8,12,3,2] [] [] t178111 = true := by
  decide +kernel
def t178110 : CertTree := (.conflictDup 2 4 6 8)
theorem t178110_ok : checkTreeNode 12 85 13 [1,6,11,9,10,4,12,8,0,3,2] [] [] t178110 = true := by
  decide +kernel
def t178109 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t178109_ok : checkTreeNode 12 85 13 [1,6,11,9,10,4,0,8,0,3,2] [12] [] t178109 = true := by
  decide +kernel
def t178108 : CertTree := (.conflictDup 0 3 8 11)
theorem t178108_ok : checkTreeNode 12 85 13 [1,6,10,9,11,4,0,8,12,3,2] [] [] t178108 = true := by
  decide +kernel
def t178107 : CertTree := (.conflictDup 3 5 6 8)
theorem t178107_ok : checkTreeNode 12 85 13 [1,6,10,9,11,4,12,8,0,3,2] [] [] t178107 = true := by
  decide +kernel
def t178106 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t178106_ok : checkTreeNode 12 85 13 [1,6,10,9,11,4,0,8,0,3,2] [12] [] t178106 = true := by
  decide +kernel
def t178105 : CertTree := (.conflictDup 1 3 8 10)
theorem t178105_ok : checkTreeNode 12 85 13 [1,6,9,11,0,4,10,8,12,3,2] [] [] t178105 = true := by
  decide +kernel
def t178104 : CertTree := (.conflictDup 1 4 4 7)
theorem t178104_ok : checkTreeNode 12 85 13 [1,6,9,11,12,4,10,8,0,3,2] [] [] t178104 = true := by
  decide +kernel
def t178103 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t178103_ok : checkTreeNode 12 85 13 [1,6,9,11,0,4,10,8,0,3,2] [12] [] t178103 = true := by
  decide +kernel
def t178102 : CertTree := (.conflictDup 1 3 8 10)
theorem t178102_ok : checkTreeNode 12 85 13 [1,6,9,11,10,4,0,8,12,3,2] [] [] t178102 = true := by
  decide +kernel
def t178101 : CertTree := (.conflictDup 2 4 6 8)
theorem t178101_ok : checkTreeNode 12 85 13 [1,6,9,11,10,4,12,8,0,3,2] [] [] t178101 = true := by
  decide +kernel
def t178100 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t178100_ok : checkTreeNode 12 85 13 [1,6,9,11,10,4,0,8,0,3,2] [12] [] t178100 = true := by
  decide +kernel
def t178099 : CertTree := (.branch false t197681 [(2,t197682),(4,t197683)])
theorem t178099_ok : checkTreeNode 12 85 13 [1,6,0,10,0,4,8,9,11,3,2] [] [] t178099 = true := by
  dsimp only [t178099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197681_ok,t197682_ok,t197683_ok]
  decide +kernel
def t178098 : CertTree := (.advance 4 6 t197680)
theorem t178098_ok : checkTreeNode 12 85 13 [1,6,0,11,9,4,8,10,0,3,2] [] [] t178098 = true := by
  dsimp only [t178098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197680_ok]
  decide +kernel
def t178097 : CertTree := (.advance 4 6 t197679)
theorem t178097_ok : checkTreeNode 12 85 13 [1,6,10,0,9,4,8,11,0,3,2] [] [] t178097 = true := by
  dsimp only [t178097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197679_ok]
  decide +kernel
def t178096 : CertTree := (.advance 8 10 t197678)
theorem t178096_ok : checkTreeNode 12 85 13 [1,6,0,9,0,4,8,11,10,3,2] [] [] t178096 = true := by
  dsimp only [t178096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197678_ok]
  decide +kernel
def t178095 : CertTree := (.advance 8 10 t197677)
theorem t178095_ok : checkTreeNode 12 85 13 [1,6,11,9,0,4,8,0,10,3,2] [] [] t178095 = true := by
  dsimp only [t178095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197677_ok]
  decide +kernel
def t178094 : CertTree := (.branch false t197674 [(2,t197675),(4,t197676)])
theorem t178094_ok : checkTreeNode 12 85 13 [1,6,0,9,0,4,8,10,11,3,2] [] [] t178094 = true := by
  dsimp only [t178094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197674_ok,t197675_ok,t197676_ok]
  decide +kernel
def t178093 : CertTree := (.branch false t197671 [(2,t197672),(8,t197673)])
theorem t178093_ok : checkTreeNode 12 85 13 [1,6,0,9,11,4,8,10,0,3,2] [] [] t178093 = true := by
  dsimp only [t178093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197671_ok,t197672_ok,t197673_ok]
  decide +kernel
def t178092 : CertTree := (.branch false t197668 [(7,t197669),(8,t197670)])
theorem t178092_ok : checkTreeNode 12 85 13 [1,6,11,9,10,4,8,0,0,3,2] [] [] t178092 = true := by
  dsimp only [t178092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197668_ok,t197669_ok,t197670_ok]
  decide +kernel
def t178091 : CertTree := (.branch false t197665 [(7,t197666),(8,t197667)])
theorem t178091_ok : checkTreeNode 12 85 13 [1,6,10,9,11,4,8,0,0,3,2] [] [] t178091 = true := by
  dsimp only [t178091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197665_ok,t197666_ok,t197667_ok]
  decide +kernel
def t178090 : CertTree := (.branch false t197662 [(4,t197663),(8,t197664)])
theorem t178090_ok : checkTreeNode 12 85 13 [1,6,9,11,0,4,8,10,0,3,2] [] [] t178090 = true := by
  dsimp only [t178090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197662_ok,t197663_ok,t197664_ok]
  decide +kernel
def t178089 : CertTree := (.branch false t197659 [(3,t197660),(8,t197661)])
theorem t178089_ok : checkTreeNode 12 85 13 [1,6,9,0,10,4,8,11,0,3,2] [] [] t178089 = true := by
  dsimp only [t178089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197659_ok,t197660_ok,t197661_ok]
  decide +kernel
def t178088 : CertTree := (.branch false t197656 [(7,t197657),(8,t197658)])
theorem t178088_ok : checkTreeNode 12 85 13 [1,6,9,11,10,4,8,0,0,3,2] [] [] t178088 = true := by
  dsimp only [t178088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197656_ok,t197657_ok,t197658_ok]
  decide +kernel
def t178087 : CertTree := (.advance 8 10 t197655)
theorem t178087_ok : checkTreeNode 12 85 13 [1,6,11,0,8,4,0,9,10,3,2] [] [] t178087 = true := by
  dsimp only [t178087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197655_ok]
  decide +kernel
def t178086 : CertTree := (.branch false t197652 [(3,t197653),(8,t197654)])
theorem t178086_ok : checkTreeNode 12 85 13 [1,6,11,0,8,4,10,9,0,3,2] [] [] t178086 = true := by
  dsimp only [t178086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197652_ok,t197653_ok,t197654_ok]
  decide +kernel
def t178085 : CertTree := (.branch false t197649 [(2,t197650),(6,t197651)])
theorem t178085_ok : checkTreeNode 12 85 13 [1,6,0,10,8,4,0,9,11,3,2] [] [] t178085 = true := by
  dsimp only [t178085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197649_ok,t197650_ok,t197651_ok]
  decide +kernel
def t178084 : CertTree := (.branch false t197646 [(2,t197647),(8,t197648)])
theorem t178084_ok : checkTreeNode 12 85 13 [1,6,0,10,8,4,11,9,0,3,2] [] [] t178084 = true := by
  dsimp only [t178084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197646_ok,t197647_ok,t197648_ok]
  decide +kernel
def t178083 : CertTree := (.branch false t197643 [(3,t197644),(8,t197645)])
theorem t178083_ok : checkTreeNode 12 85 13 [1,6,10,0,8,4,11,9,0,3,2] [] [] t178083 = true := by
  dsimp only [t178083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197643_ok,t197644_ok,t197645_ok]
  decide +kernel
def t178082 : CertTree := (.branch false t197640 [(6,t197641),(8,t197642)])
theorem t178082_ok : checkTreeNode 12 85 13 [1,6,10,11,8,4,0,9,0,3,2] [] [] t178082 = true := by
  dsimp only [t178082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197640_ok,t197641_ok,t197642_ok]
  decide +kernel
def t178081 : CertTree := (.advance 5 7 t197639)
theorem t178081_ok : checkTreeNode 12 85 13 [1,6,11,0,8,4,9,10,0,3,2] [] [] t178081 = true := by
  dsimp only [t178081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197639_ok]
  decide +kernel
def t178080 : CertTree := (.advance 5 7 t197638)
theorem t178080_ok : checkTreeNode 12 85 13 [1,6,0,10,8,4,9,11,0,3,2] [] [] t178080 = true := by
  dsimp only [t178080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197638_ok]
  decide +kernel
def t178079 : CertTree := (.advance 5 7 t197637)
theorem t178079_ok : checkTreeNode 12 85 13 [1,6,10,0,8,4,9,11,0,3,2] [] [] t178079 = true := by
  dsimp only [t178079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197637_ok]
  decide +kernel
def t178078 : CertTree := (.branch false t197634 [(6,t197635),(8,t197636)])
theorem t178078_ok : checkTreeNode 12 85 13 [1,6,9,11,8,4,0,10,0,3,2] [] [] t178078 = true := by
  dsimp only [t178078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197634_ok,t197635_ok,t197636_ok]
  decide +kernel
def t178077 : CertTree := (.branch false t197631 [(3,t197632),(8,t197633)])
theorem t178077_ok : checkTreeNode 12 85 13 [1,6,9,0,8,4,10,11,0,3,2] [] [] t178077 = true := by
  dsimp only [t178077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197631_ok,t197632_ok,t197633_ok]
  decide +kernel
def t178076 : CertTree := (.branch false t197628 [(7,t197629),(8,t197630)])
theorem t178076_ok : checkTreeNode 12 85 13 [1,6,9,11,8,4,10,0,0,3,2] [] [] t178076 = true := by
  dsimp only [t178076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197628_ok,t197629_ok,t197630_ok]
  decide +kernel
def t178075 : CertTree := (.branch false t197625 [(6,t197626),(8,t197627)])
theorem t178075_ok : checkTreeNode 12 85 13 [1,6,9,10,8,4,0,11,0,3,2] [] [] t178075 = true := by
  dsimp only [t178075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197625_ok,t197626_ok,t197627_ok]
  decide +kernel
def t145395 : CertTree := (.advance 8 10 t178131)
theorem t145395_ok : checkTreeNode 12 85 12 [1,6,0,10,0,4,11,8,9,3,2] [] [] t145395 = true := by
  dsimp only [t145395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178131_ok]
  decide +kernel
def t145394 : CertTree := (.advance 8 10 t178130)
theorem t145394_ok : checkTreeNode 12 85 12 [1,6,0,10,11,4,0,8,9,3,2] [] [] t145394 = true := by
  dsimp only [t145394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178130_ok]
  decide +kernel
def t145393 : CertTree := (.conflictDup 1 3 7 9)
theorem t145393_ok : checkTreeNode 12 85 12 [1,6,11,10,0,4,0,8,9,3,2] [] [] t145393 = true := by
  decide +kernel
def t145392 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145392_ok : checkTreeNode 12 85 12 [1,6,0,10,0,4,0,8,9,3,2] [11] [] t145392 = true := by
  decide +kernel
def t145391 : CertTree := (.conflictDup 4 6 8 10)
theorem t145391_ok : checkTreeNode 12 85 12 [1,6,0,0,10,4,9,8,11,3,2] [] [] t145391 = true := by
  decide +kernel
def t145390 : CertTree := (.conflictDup 3 5 5 8)
theorem t145390_ok : checkTreeNode 12 85 12 [1,6,0,11,10,4,9,8,0,3,2] [] [] t145390 = true := by
  decide +kernel
def t145389 : CertTree := (.conflictDup 1 3 6 8)
theorem t145389_ok : checkTreeNode 12 85 12 [1,6,11,0,10,4,9,8,0,3,2] [] [] t145389 = true := by
  decide +kernel
def t145388 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t145388_ok : checkTreeNode 12 85 12 [1,6,0,0,10,4,9,8,0,3,2] [11] [] t145388 = true := by
  decide +kernel
def t145387 : CertTree := (.branch false t178127 [(2,t178128),(4,t178129)])
theorem t145387_ok : checkTreeNode 12 85 12 [1,6,0,10,0,4,9,8,11,3,2] [] [] t145387 = true := by
  dsimp only [t145387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178127_ok,t178128_ok,t178129_ok]
  decide +kernel
def t145386 : CertTree := (.conflictDup 3 5 5 8)
theorem t145386_ok : checkTreeNode 12 85 12 [1,6,0,10,11,4,9,8,0,3,2] [] [] t145386 = true := by
  decide +kernel
def t145385 : CertTree := (.conflictDup 1 3 6 8)
theorem t145385_ok : checkTreeNode 12 85 12 [1,6,11,10,0,4,9,8,0,3,2] [] [] t145385 = true := by
  decide +kernel
def t145384 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t145384_ok : checkTreeNode 12 85 12 [1,6,0,10,0,4,9,8,0,3,2] [11] [] t145384 = true := by
  decide +kernel
def t145383 : CertTree := (.conflictDup 5 7 8 10)
theorem t145383_ok : checkTreeNode 12 85 12 [1,6,0,0,9,4,10,8,11,3,2] [] [] t145383 = true := by
  decide +kernel
def t145382 : CertTree := (.branch false t178124 [(2,t178125),(8,t178126)])
theorem t145382_ok : checkTreeNode 12 85 12 [1,6,0,11,9,4,10,8,0,3,2] [] [] t145382 = true := by
  dsimp only [t145382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178124_ok,t178125_ok,t178126_ok]
  decide +kernel
def t145381 : CertTree := (.conflictDup 0 3 6 8)
theorem t145381_ok : checkTreeNode 12 85 12 [1,6,11,0,9,4,10,8,0,3,2] [] [] t145381 = true := by
  decide +kernel
def t145380 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t145380_ok : checkTreeNode 12 85 12 [1,6,0,0,9,4,10,8,0,3,2] [11] [] t145380 = true := by
  decide +kernel
def t145379 : CertTree := (.conflictDup 3 5 7 9)
theorem t145379_ok : checkTreeNode 12 85 12 [1,6,0,10,9,4,0,8,11,3,2] [] [] t145379 = true := by
  decide +kernel
def t145378 : CertTree := (.conflictDup 3 5 6 8)
theorem t145378_ok : checkTreeNode 12 85 12 [1,6,0,10,9,4,11,8,0,3,2] [] [] t145378 = true := by
  decide +kernel
def t145377 : CertTree := (.branch false t178121 [(6,t178122),(8,t178123)])
theorem t145377_ok : checkTreeNode 12 85 12 [1,6,11,10,9,4,0,8,0,3,2] [] [] t145377 = true := by
  dsimp only [t145377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178121_ok,t178122_ok,t178123_ok]
  decide +kernel
def t145376 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t145376_ok : checkTreeNode 12 85 12 [1,6,0,10,9,4,0,8,0,3,2] [11] [] t145376 = true := by
  decide +kernel
def t145375 : CertTree := (.conflictDup 1 3 8 11)
theorem t145375_ok : checkTreeNode 12 85 12 [1,6,10,0,9,4,0,8,11,3,2] [] [] t145375 = true := by
  decide +kernel
def t145374 : CertTree := (.branch false t178118 [(3,t178119),(8,t178120)])
theorem t145374_ok : checkTreeNode 12 85 12 [1,6,10,0,9,4,11,8,0,3,2] [] [] t145374 = true := by
  dsimp only [t145374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178118_ok,t178119_ok,t178120_ok]
  decide +kernel
def t145373 : CertTree := (.branch false t178115 [(6,t178116),(8,t178117)])
theorem t145373_ok : checkTreeNode 12 85 12 [1,6,10,11,9,4,0,8,0,3,2] [] [] t145373 = true := by
  dsimp only [t145373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178115_ok,t178116_ok,t178117_ok]
  decide +kernel
def t145372 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t145372_ok : checkTreeNode 12 85 12 [1,6,10,0,9,4,0,8,0,3,2] [11] [] t145372 = true := by
  decide +kernel
def t145371 : CertTree := (.conflictDup 5 7 8 11)
theorem t145371_ok : checkTreeNode 12 85 12 [1,6,0,9,0,4,11,8,10,3,2] [] [] t145371 = true := by
  decide +kernel
def t145370 : CertTree := (.conflictDup 4 6 8 11)
theorem t145370_ok : checkTreeNode 12 85 12 [1,6,0,9,11,4,0,8,10,3,2] [] [] t145370 = true := by
  decide +kernel
def t145369 : CertTree := (.conflictDup 0 3 7 9)
theorem t145369_ok : checkTreeNode 12 85 12 [1,6,11,9,0,4,0,8,10,3,2] [] [] t145369 = true := by
  decide +kernel
def t145368 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145368_ok : checkTreeNode 12 85 12 [1,6,0,9,0,4,0,8,10,3,2] [11] [] t145368 = true := by
  decide +kernel
def t145367 : CertTree := (.conflictDup 5 7 8 10)
theorem t145367_ok : checkTreeNode 12 85 12 [1,6,0,9,0,4,10,8,11,3,2] [] [] t145367 = true := by
  decide +kernel
def t145366 : CertTree := (.branch false t178112 [(2,t178113),(8,t178114)])
theorem t145366_ok : checkTreeNode 12 85 12 [1,6,0,9,11,4,10,8,0,3,2] [] [] t145366 = true := by
  dsimp only [t145366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178112_ok,t178113_ok,t178114_ok]
  decide +kernel
def t145365 : CertTree := (.conflictDup 0 3 6 8)
theorem t145365_ok : checkTreeNode 12 85 12 [1,6,11,9,0,4,10,8,0,3,2] [] [] t145365 = true := by
  decide +kernel
def t145364 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t145364_ok : checkTreeNode 12 85 12 [1,6,0,9,0,4,10,8,0,3,2] [11] [] t145364 = true := by
  decide +kernel
def t145363 : CertTree := (.conflictDup 4 6 8 10)
theorem t145363_ok : checkTreeNode 12 85 12 [1,6,0,9,10,4,0,8,11,3,2] [] [] t145363 = true := by
  decide +kernel
def t145362 : CertTree := (.conflictDup 3 5 6 8)
theorem t145362_ok : checkTreeNode 12 85 12 [1,6,0,9,10,4,11,8,0,3,2] [] [] t145362 = true := by
  decide +kernel
def t145361 : CertTree := (.branch false t178109 [(6,t178110),(8,t178111)])
theorem t145361_ok : checkTreeNode 12 85 12 [1,6,11,9,10,4,0,8,0,3,2] [] [] t145361 = true := by
  dsimp only [t145361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178109_ok,t178110_ok,t178111_ok]
  decide +kernel
def t145360 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t145360_ok : checkTreeNode 12 85 12 [1,6,0,9,10,4,0,8,0,3,2] [11] [] t145360 = true := by
  decide +kernel
def t145359 : CertTree := (.conflictDup 1 3 8 11)
theorem t145359_ok : checkTreeNode 12 85 12 [1,6,10,9,0,4,0,8,11,3,2] [] [] t145359 = true := by
  decide +kernel
def t145358 : CertTree := (.conflictDup 2 4 6 8)
theorem t145358_ok : checkTreeNode 12 85 12 [1,6,10,9,0,4,11,8,0,3,2] [] [] t145358 = true := by
  decide +kernel
def t145357 : CertTree := (.branch false t178106 [(6,t178107),(8,t178108)])
theorem t145357_ok : checkTreeNode 12 85 12 [1,6,10,9,11,4,0,8,0,3,2] [] [] t145357 = true := by
  dsimp only [t145357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178106_ok,t178107_ok,t178108_ok]
  decide +kernel
def t145356 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t145356_ok : checkTreeNode 12 85 12 [1,6,10,9,0,4,0,8,0,3,2] [11] [] t145356 = true := by
  decide +kernel
def t145355 : CertTree := (.conflictDup 0 3 8 11)
theorem t145355_ok : checkTreeNode 12 85 12 [1,6,9,0,0,4,10,8,11,3,2] [] [] t145355 = true := by
  decide +kernel
def t145354 : CertTree := (.conflictDup 1 3 4 6)
theorem t145354_ok : checkTreeNode 12 85 12 [1,6,9,0,11,4,10,8,0,3,2] [] [] t145354 = true := by
  decide +kernel
def t145353 : CertTree := (.branch false t178103 [(4,t178104),(8,t178105)])
theorem t145353_ok : checkTreeNode 12 85 12 [1,6,9,11,0,4,10,8,0,3,2] [] [] t145353 = true := by
  dsimp only [t145353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178103_ok,t178104_ok,t178105_ok]
  decide +kernel
def t145352 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t145352_ok : checkTreeNode 12 85 12 [1,6,9,0,0,4,10,8,0,3,2] [11] [] t145352 = true := by
  decide +kernel
def t145351 : CertTree := (.conflictDup 0 3 8 11)
theorem t145351_ok : checkTreeNode 12 85 12 [1,6,9,0,10,4,0,8,11,3,2] [] [] t145351 = true := by
  decide +kernel
def t145350 : CertTree := (.conflictDup 1 3 5 7)
theorem t145350_ok : checkTreeNode 12 85 12 [1,6,9,0,10,4,11,8,0,3,2] [] [] t145350 = true := by
  decide +kernel
def t145349 : CertTree := (.branch false t178100 [(6,t178101),(8,t178102)])
theorem t145349_ok : checkTreeNode 12 85 12 [1,6,9,11,10,4,0,8,0,3,2] [] [] t145349 = true := by
  dsimp only [t145349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178100_ok,t178101_ok,t178102_ok]
  decide +kernel
def t145348 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t145348_ok : checkTreeNode 12 85 12 [1,6,9,0,10,4,0,8,0,3,2] [11] [] t145348 = true := by
  decide +kernel
def t145347 : CertTree := (.conflictDup 0 3 8 11)
theorem t145347_ok : checkTreeNode 12 85 12 [1,6,9,10,0,4,0,8,11,3,2] [] [] t145347 = true := by
  decide +kernel
def t145346 : CertTree := (.conflictDup 2 4 6 8)
theorem t145346_ok : checkTreeNode 12 85 12 [1,6,9,10,0,4,11,8,0,3,2] [] [] t145346 = true := by
  decide +kernel
def t145345 : CertTree := (.conflictDup 1 3 4 6)
theorem t145345_ok : checkTreeNode 12 85 12 [1,6,9,10,11,4,0,8,0,3,2] [] [] t145345 = true := by
  decide +kernel
def t145344 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t145344_ok : checkTreeNode 12 85 12 [1,6,9,10,0,4,0,8,0,3,2] [11] [] t145344 = true := by
  decide +kernel
def t145343 : CertTree := (.conflictDup 4 6 8 10)
theorem t145343_ok : checkTreeNode 12 85 12 [1,6,0,0,10,4,8,9,11,3,2] [] [] t145343 = true := by
  decide +kernel
def t145342 : CertTree := (.conflictDup 3 5 5 8)
theorem t145342_ok : checkTreeNode 12 85 12 [1,6,0,11,10,4,8,9,0,3,2] [] [] t145342 = true := by
  decide +kernel
def t145341 : CertTree := (.conflictDup 1 3 6 8)
theorem t145341_ok : checkTreeNode 12 85 12 [1,6,11,0,10,4,8,9,0,3,2] [] [] t145341 = true := by
  decide +kernel
def t145340 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t145340_ok : checkTreeNode 12 85 12 [1,6,0,0,10,4,8,9,0,3,2] [11] [] t145340 = true := by
  decide +kernel
def t145339 : CertTree := (.advance 5 7 t178099)
theorem t145339_ok : checkTreeNode 12 85 12 [1,6,0,10,0,4,8,9,11,3,2] [] [] t145339 = true := by
  dsimp only [t145339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178099_ok]
  decide +kernel
def t145338 : CertTree := (.conflictDup 3 5 5 8)
theorem t145338_ok : checkTreeNode 12 85 12 [1,6,0,10,11,4,8,9,0,3,2] [] [] t145338 = true := by
  decide +kernel
def t145337 : CertTree := (.conflictDup 1 3 6 8)
theorem t145337_ok : checkTreeNode 12 85 12 [1,6,11,10,0,4,8,9,0,3,2] [] [] t145337 = true := by
  decide +kernel
def t145336 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t145336_ok : checkTreeNode 12 85 12 [1,6,0,10,0,4,8,9,0,3,2] [11] [] t145336 = true := by
  decide +kernel
def t145335 : CertTree := (.conflictDup 4 7 7 9)
theorem t145335_ok : checkTreeNode 12 85 12 [1,6,0,0,9,4,8,10,11,3,2] [] [] t145335 = true := by
  decide +kernel
def t145334 : CertTree := (.advance 5 7 t178098)
theorem t145334_ok : checkTreeNode 12 85 12 [1,6,0,11,9,4,8,10,0,3,2] [] [] t145334 = true := by
  dsimp only [t145334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178098_ok]
  decide +kernel
def t145333 : CertTree := (.conflictDup 0 3 6 8)
theorem t145333_ok : checkTreeNode 12 85 12 [1,6,11,0,9,4,8,10,0,3,2] [] [] t145333 = true := by
  decide +kernel
def t145332 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t145332_ok : checkTreeNode 12 85 12 [1,6,0,0,9,4,8,10,0,3,2] [11] [] t145332 = true := by
  decide +kernel
def t145331 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t145331_ok : checkTreeNode 12 85 12 [1,6,0,10,9,4,8,0,11,3,2] [] [] t145331 = true := by
  decide +kernel
def t145330 : CertTree := (.conflictDup 3 5 6 8)
theorem t145330_ok : checkTreeNode 12 85 12 [1,6,0,10,9,4,8,11,0,3,2] [] [] t145330 = true := by
  decide +kernel
def t145329 : CertTree := (.conflictDup 2 4 4 7)
theorem t145329_ok : checkTreeNode 12 85 12 [1,6,11,10,9,4,8,0,0,3,2] [] [] t145329 = true := by
  decide +kernel
def t145328 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t145328_ok : checkTreeNode 12 85 12 [1,6,0,10,9,4,8,0,0,3,2] [11] [] t145328 = true := by
  decide +kernel
def t145327 : CertTree := (.conflictDup 1 3 8 11)
theorem t145327_ok : checkTreeNode 12 85 12 [1,6,10,0,9,4,8,0,11,3,2] [] [] t145327 = true := by
  decide +kernel
def t145326 : CertTree := (.advance 5 7 t178097)
theorem t145326_ok : checkTreeNode 12 85 12 [1,6,10,0,9,4,8,11,0,3,2] [] [] t145326 = true := by
  dsimp only [t145326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178097_ok]
  decide +kernel
def t145325 : CertTree := (.conflictDup 2 4 4 7)
theorem t145325_ok : checkTreeNode 12 85 12 [1,6,10,11,9,4,8,0,0,3,2] [] [] t145325 = true := by
  decide +kernel
def t145324 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t145324_ok : checkTreeNode 12 85 12 [1,6,10,0,9,4,8,0,0,3,2] [11] [] t145324 = true := by
  decide +kernel
def t145323 : CertTree := (.advance 5 7 t178096)
theorem t145323_ok : checkTreeNode 12 85 12 [1,6,0,9,0,4,8,11,10,3,2] [] [] t145323 = true := by
  dsimp only [t145323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178096_ok]
  decide +kernel
def t145322 : CertTree := (.conflictDup 4 6 8 11)
theorem t145322_ok : checkTreeNode 12 85 12 [1,6,0,9,11,4,8,0,10,3,2] [] [] t145322 = true := by
  decide +kernel
def t145321 : CertTree := (.advance 5 7 t178095)
theorem t145321_ok : checkTreeNode 12 85 12 [1,6,11,9,0,4,8,0,10,3,2] [] [] t145321 = true := by
  dsimp only [t145321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178095_ok]
  decide +kernel
def t145320 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t145320_ok : checkTreeNode 12 85 12 [1,6,0,9,0,4,8,0,10,3,2] [11] [] t145320 = true := by
  decide +kernel
def t145319 : CertTree := (.advance 5 7 t178094)
theorem t145319_ok : checkTreeNode 12 85 12 [1,6,0,9,0,4,8,10,11,3,2] [] [] t145319 = true := by
  dsimp only [t145319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178094_ok]
  decide +kernel
def t145318 : CertTree := (.advance 5 7 t178093)
theorem t145318_ok : checkTreeNode 12 85 12 [1,6,0,9,11,4,8,10,0,3,2] [] [] t145318 = true := by
  dsimp only [t145318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178093_ok]
  decide +kernel
def t145317 : CertTree := (.conflictDup 0 3 6 8)
theorem t145317_ok : checkTreeNode 12 85 12 [1,6,11,9,0,4,8,10,0,3,2] [] [] t145317 = true := by
  decide +kernel
def t145316 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t145316_ok : checkTreeNode 12 85 12 [1,6,0,9,0,4,8,10,0,3,2] [11] [] t145316 = true := by
  decide +kernel
def t145315 : CertTree := (.conflictDup 4 6 8 10)
theorem t145315_ok : checkTreeNode 12 85 12 [1,6,0,9,10,4,8,0,11,3,2] [] [] t145315 = true := by
  decide +kernel
def t145314 : CertTree := (.conflictDup 3 5 6 8)
theorem t145314_ok : checkTreeNode 12 85 12 [1,6,0,9,10,4,8,11,0,3,2] [] [] t145314 = true := by
  decide +kernel
def t145313 : CertTree := (.advance 5 7 t178092)
theorem t145313_ok : checkTreeNode 12 85 12 [1,6,11,9,10,4,8,0,0,3,2] [] [] t145313 = true := by
  dsimp only [t145313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178092_ok]
  decide +kernel
def t145312 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t145312_ok : checkTreeNode 12 85 12 [1,6,0,9,10,4,8,0,0,3,2] [11] [] t145312 = true := by
  decide +kernel
def t145311 : CertTree := (.conflictDup 1 3 8 11)
theorem t145311_ok : checkTreeNode 12 85 12 [1,6,10,9,0,4,8,0,11,3,2] [] [] t145311 = true := by
  decide +kernel
def t145310 : CertTree := (.conflictDup 2 4 6 8)
theorem t145310_ok : checkTreeNode 12 85 12 [1,6,10,9,0,4,8,11,0,3,2] [] [] t145310 = true := by
  decide +kernel
def t145309 : CertTree := (.advance 5 7 t178091)
theorem t145309_ok : checkTreeNode 12 85 12 [1,6,10,9,11,4,8,0,0,3,2] [] [] t145309 = true := by
  dsimp only [t145309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178091_ok]
  decide +kernel
def t145308 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t145308_ok : checkTreeNode 12 85 12 [1,6,10,9,0,4,8,0,0,3,2] [11] [] t145308 = true := by
  decide +kernel
def t145307 : CertTree := (.conflictDup 0 3 8 11)
theorem t145307_ok : checkTreeNode 12 85 12 [1,6,9,0,0,4,8,10,11,3,2] [] [] t145307 = true := by
  decide +kernel
def t145306 : CertTree := (.conflictDup 1 3 4 6)
theorem t145306_ok : checkTreeNode 12 85 12 [1,6,9,0,11,4,8,10,0,3,2] [] [] t145306 = true := by
  decide +kernel
def t145305 : CertTree := (.advance 5 7 t178090)
theorem t145305_ok : checkTreeNode 12 85 12 [1,6,9,11,0,4,8,10,0,3,2] [] [] t145305 = true := by
  dsimp only [t145305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178090_ok]
  decide +kernel
def t145304 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t145304_ok : checkTreeNode 12 85 12 [1,6,9,0,0,4,8,10,0,3,2] [11] [] t145304 = true := by
  decide +kernel
def t145303 : CertTree := (.conflictDup 0 3 8 11)
theorem t145303_ok : checkTreeNode 12 85 12 [1,6,9,0,10,4,8,0,11,3,2] [] [] t145303 = true := by
  decide +kernel
def t145302 : CertTree := (.advance 5 7 t178089)
theorem t145302_ok : checkTreeNode 12 85 12 [1,6,9,0,10,4,8,11,0,3,2] [] [] t145302 = true := by
  dsimp only [t145302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178089_ok]
  decide +kernel
def t145301 : CertTree := (.advance 5 7 t178088)
theorem t145301_ok : checkTreeNode 12 85 12 [1,6,9,11,10,4,8,0,0,3,2] [] [] t145301 = true := by
  dsimp only [t145301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178088_ok]
  decide +kernel
def t145300 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t145300_ok : checkTreeNode 12 85 12 [1,6,9,0,10,4,8,0,0,3,2] [11] [] t145300 = true := by
  decide +kernel
def t145299 : CertTree := (.conflictDup 0 3 8 11)
theorem t145299_ok : checkTreeNode 12 85 12 [1,6,9,10,0,4,8,0,11,3,2] [] [] t145299 = true := by
  decide +kernel
def t145298 : CertTree := (.conflictDup 2 4 6 8)
theorem t145298_ok : checkTreeNode 12 85 12 [1,6,9,10,0,4,8,11,0,3,2] [] [] t145298 = true := by
  decide +kernel
def t145297 : CertTree := (.conflictDup 1 3 4 6)
theorem t145297_ok : checkTreeNode 12 85 12 [1,6,9,10,11,4,8,0,0,3,2] [] [] t145297 = true := by
  decide +kernel
def t145296 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t145296_ok : checkTreeNode 12 85 12 [1,6,9,10,0,4,8,0,0,3,2] [11] [] t145296 = true := by
  decide +kernel
def t145295 : CertTree := (.conflictDup 5 7 8 11)
theorem t145295_ok : checkTreeNode 12 85 12 [1,6,0,0,8,4,11,9,10,3,2] [] [] t145295 = true := by
  decide +kernel
def t145294 : CertTree := (.conflictDup 3 5 7 9)
theorem t145294_ok : checkTreeNode 12 85 12 [1,6,0,11,8,4,0,9,10,3,2] [] [] t145294 = true := by
  decide +kernel
def t145293 : CertTree := (.advance 4 6 t178087)
theorem t145293_ok : checkTreeNode 12 85 12 [1,6,11,0,8,4,0,9,10,3,2] [] [] t145293 = true := by
  dsimp only [t145293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178087_ok]
  decide +kernel
def t145292 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t145292_ok : checkTreeNode 12 85 12 [1,6,0,0,8,4,0,9,10,3,2] [11] [] t145292 = true := by
  decide +kernel
def t145291 : CertTree := (.conflictDup 5 7 8 10)
theorem t145291_ok : checkTreeNode 12 85 12 [1,6,0,0,8,4,10,9,11,3,2] [] [] t145291 = true := by
  decide +kernel
def t145290 : CertTree := (.conflictDup 3 5 6 8)
theorem t145290_ok : checkTreeNode 12 85 12 [1,6,0,11,8,4,10,9,0,3,2] [] [] t145290 = true := by
  decide +kernel
def t145289 : CertTree := (.advance 4 6 t178086)
theorem t145289_ok : checkTreeNode 12 85 12 [1,6,11,0,8,4,10,9,0,3,2] [] [] t145289 = true := by
  dsimp only [t145289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178086_ok]
  decide +kernel
def t145288 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t145288_ok : checkTreeNode 12 85 12 [1,6,0,0,8,4,10,9,0,3,2] [11] [] t145288 = true := by
  decide +kernel
def t145287 : CertTree := (.advance 4 6 t178085)
theorem t145287_ok : checkTreeNode 12 85 12 [1,6,0,10,8,4,0,9,11,3,2] [] [] t145287 = true := by
  dsimp only [t145287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178085_ok]
  decide +kernel
def t145286 : CertTree := (.advance 4 6 t178084)
theorem t145286_ok : checkTreeNode 12 85 12 [1,6,0,10,8,4,11,9,0,3,2] [] [] t145286 = true := by
  dsimp only [t145286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178084_ok]
  decide +kernel
def t145285 : CertTree := (.conflictDup 0 3 3 5)
theorem t145285_ok : checkTreeNode 12 85 12 [1,6,11,10,8,4,0,9,0,3,2] [] [] t145285 = true := by
  decide +kernel
def t145284 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t145284_ok : checkTreeNode 12 85 12 [1,6,0,10,8,4,0,9,0,3,2] [11] [] t145284 = true := by
  decide +kernel
def t145283 : CertTree := (.conflictDup 1 3 8 11)
theorem t145283_ok : checkTreeNode 12 85 12 [1,6,10,0,8,4,0,9,11,3,2] [] [] t145283 = true := by
  decide +kernel
def t145282 : CertTree := (.advance 4 6 t178083)
theorem t145282_ok : checkTreeNode 12 85 12 [1,6,10,0,8,4,11,9,0,3,2] [] [] t145282 = true := by
  dsimp only [t145282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178083_ok]
  decide +kernel
def t145281 : CertTree := (.advance 4 6 t178082)
theorem t145281_ok : checkTreeNode 12 85 12 [1,6,10,11,8,4,0,9,0,3,2] [] [] t145281 = true := by
  dsimp only [t145281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178082_ok]
  decide +kernel
def t145280 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t145280_ok : checkTreeNode 12 85 12 [1,6,10,0,8,4,0,9,0,3,2] [11] [] t145280 = true := by
  decide +kernel
def t145279 : CertTree := (.conflictDup 4 7 7 9)
theorem t145279_ok : checkTreeNode 12 85 12 [1,6,0,0,8,4,9,10,11,3,2] [] [] t145279 = true := by
  decide +kernel
def t145278 : CertTree := (.conflictDup 3 5 6 8)
theorem t145278_ok : checkTreeNode 12 85 12 [1,6,0,11,8,4,9,10,0,3,2] [] [] t145278 = true := by
  decide +kernel
def t145277 : CertTree := (.advance 4 6 t178081)
theorem t145277_ok : checkTreeNode 12 85 12 [1,6,11,0,8,4,9,10,0,3,2] [] [] t145277 = true := by
  dsimp only [t145277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178081_ok]
  decide +kernel
def t145276 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t145276_ok : checkTreeNode 12 85 12 [1,6,0,0,8,4,9,10,0,3,2] [11] [] t145276 = true := by
  decide +kernel
def t145275 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t145275_ok : checkTreeNode 12 85 12 [1,6,0,10,8,4,9,0,11,3,2] [] [] t145275 = true := by
  decide +kernel
def t145274 : CertTree := (.advance 4 6 t178080)
theorem t145274_ok : checkTreeNode 12 85 12 [1,6,0,10,8,4,9,11,0,3,2] [] [] t145274 = true := by
  dsimp only [t145274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178080_ok]
  decide +kernel
def t145273 : CertTree := (.conflictDup 2 4 4 7)
theorem t145273_ok : checkTreeNode 12 85 12 [1,6,11,10,8,4,9,0,0,3,2] [] [] t145273 = true := by
  decide +kernel
def t145272 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t145272_ok : checkTreeNode 12 85 12 [1,6,0,10,8,4,9,0,0,3,2] [11] [] t145272 = true := by
  decide +kernel
def t145271 : CertTree := (.conflictDup 1 3 8 11)
theorem t145271_ok : checkTreeNode 12 85 12 [1,6,10,0,8,4,9,0,11,3,2] [] [] t145271 = true := by
  decide +kernel
def t145270 : CertTree := (.advance 4 6 t178079)
theorem t145270_ok : checkTreeNode 12 85 12 [1,6,10,0,8,4,9,11,0,3,2] [] [] t145270 = true := by
  dsimp only [t145270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178079_ok]
  decide +kernel
def t145269 : CertTree := (.conflictDup 2 4 4 7)
theorem t145269_ok : checkTreeNode 12 85 12 [1,6,10,11,8,4,9,0,0,3,2] [] [] t145269 = true := by
  decide +kernel
def t145268 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t145268_ok : checkTreeNode 12 85 12 [1,6,10,0,8,4,9,0,0,3,2] [11] [] t145268 = true := by
  decide +kernel
def t145267 : CertTree := (.conflictDup 3 6 7 9)
theorem t145267_ok : checkTreeNode 12 85 12 [1,6,0,9,8,4,0,11,10,3,2] [] [] t145267 = true := by
  decide +kernel
def t145266 : CertTree := (.conflictDup 5 7 8 11)
theorem t145266_ok : checkTreeNode 12 85 12 [1,6,0,9,8,4,11,0,10,3,2] [] [] t145266 = true := by
  decide +kernel
def t145265 : CertTree := (.conflictDup 1 3 3 5)
theorem t145265_ok : checkTreeNode 12 85 12 [1,6,11,9,8,4,0,0,10,3,2] [] [] t145265 = true := by
  decide +kernel
def t145264 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t145264_ok : checkTreeNode 12 85 12 [1,6,0,9,8,4,0,0,10,3,2] [11] [] t145264 = true := by
  decide +kernel
def t145263 : CertTree := (.conflictDup 3 6 7 9)
theorem t145263_ok : checkTreeNode 12 85 12 [1,6,0,9,8,4,0,10,11,3,2] [] [] t145263 = true := by
  decide +kernel
def t145262 : CertTree := (.conflictDup 3 6 6 8)
theorem t145262_ok : checkTreeNode 12 85 12 [1,6,0,9,8,4,11,10,0,3,2] [] [] t145262 = true := by
  decide +kernel
def t145261 : CertTree := (.conflictDup 1 3 3 5)
theorem t145261_ok : checkTreeNode 12 85 12 [1,6,11,9,8,4,0,10,0,3,2] [] [] t145261 = true := by
  decide +kernel
def t145260 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t145260_ok : checkTreeNode 12 85 12 [1,6,0,9,8,4,0,10,0,3,2] [11] [] t145260 = true := by
  decide +kernel
def t145259 : CertTree := (.conflictDup 5 7 8 10)
theorem t145259_ok : checkTreeNode 12 85 12 [1,6,0,9,8,4,10,0,11,3,2] [] [] t145259 = true := by
  decide +kernel
def t145258 : CertTree := (.conflictDup 3 6 6 8)
theorem t145258_ok : checkTreeNode 12 85 12 [1,6,0,9,8,4,10,11,0,3,2] [] [] t145258 = true := by
  decide +kernel
def t145257 : CertTree := (.conflictDup 1 3 3 5)
theorem t145257_ok : checkTreeNode 12 85 12 [1,6,11,9,8,4,10,0,0,3,2] [] [] t145257 = true := by
  decide +kernel
def t145256 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t145256_ok : checkTreeNode 12 85 12 [1,6,0,9,8,4,10,0,0,3,2] [11] [] t145256 = true := by
  decide +kernel
def t145255 : CertTree := (.conflictDup 0 3 8 11)
theorem t145255_ok : checkTreeNode 12 85 12 [1,6,9,0,8,4,0,10,11,3,2] [] [] t145255 = true := by
  decide +kernel
def t145254 : CertTree := (.conflictDup 1 3 5 7)
theorem t145254_ok : checkTreeNode 12 85 12 [1,6,9,0,8,4,11,10,0,3,2] [] [] t145254 = true := by
  decide +kernel
def t145253 : CertTree := (.advance 4 6 t178078)
theorem t145253_ok : checkTreeNode 12 85 12 [1,6,9,11,8,4,0,10,0,3,2] [] [] t145253 = true := by
  dsimp only [t145253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178078_ok]
  decide +kernel
def t145252 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t145252_ok : checkTreeNode 12 85 12 [1,6,9,0,8,4,0,10,0,3,2] [11] [] t145252 = true := by
  decide +kernel
def t145251 : CertTree := (.conflictDup 0 3 8 11)
theorem t145251_ok : checkTreeNode 12 85 12 [1,6,9,0,8,4,10,0,11,3,2] [] [] t145251 = true := by
  decide +kernel
def t145250 : CertTree := (.advance 4 6 t178077)
theorem t145250_ok : checkTreeNode 12 85 12 [1,6,9,0,8,4,10,11,0,3,2] [] [] t145250 = true := by
  dsimp only [t145250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178077_ok]
  decide +kernel
def t145249 : CertTree := (.advance 4 6 t178076)
theorem t145249_ok : checkTreeNode 12 85 12 [1,6,9,11,8,4,10,0,0,3,2] [] [] t145249 = true := by
  dsimp only [t145249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178076_ok]
  decide +kernel
def t145248 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t145248_ok : checkTreeNode 12 85 12 [1,6,9,0,8,4,10,0,0,3,2] [11] [] t145248 = true := by
  decide +kernel
def t145247 : CertTree := (.conflictDup 0 3 8 11)
theorem t145247_ok : checkTreeNode 12 85 12 [1,6,9,10,8,4,0,0,11,3,2] [] [] t145247 = true := by
  decide +kernel
def t145246 : CertTree := (.advance 4 6 t178075)
theorem t145246_ok : checkTreeNode 12 85 12 [1,6,9,10,8,4,0,11,0,3,2] [] [] t145246 = true := by
  dsimp only [t145246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178075_ok]
  decide +kernel
def t145245 : CertTree := (.conflictDup 1 3 5 7)
theorem t145245_ok : checkTreeNode 12 85 12 [1,6,9,10,8,4,11,0,0,3,2] [] [] t145245 = true := by
  decide +kernel
def t145244 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t145244_ok : checkTreeNode 12 85 12 [1,6,9,10,8,4,0,0,0,3,2] [11] [] t145244 = true := by
  decide +kernel
def t105946 : CertTree := (.conflictDup 5 7 8 11)
theorem t105946_ok : checkTreeNode 12 85 11 [1,6,0,0,0,4,10,8,9,3,2] [] [] t105946 = true := by
  decide +kernel
def t105945 : CertTree := (.conflictDup 4 6 8 11)
theorem t105945_ok : checkTreeNode 12 85 11 [1,6,0,0,10,4,0,8,9,3,2] [] [] t105945 = true := by
  decide +kernel
def t105944 : CertTree := (.branch false t145392 [(2,t145393),(4,t145394),(6,t145395)])
theorem t105944_ok : checkTreeNode 12 85 11 [1,6,0,10,0,4,0,8,9,3,2] [] [] t105944 = true := by
  dsimp only [t105944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145392_ok,t145393_ok,t145394_ok,t145395_ok]
  decide +kernel
def t105943 : CertTree := (.conflictDup 0 3 7 9)
theorem t105943_ok : checkTreeNode 12 85 11 [1,6,10,0,0,4,0,8,9,3,2] [] [] t105943 = true := by
  decide +kernel
def t105942 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t105942_ok : checkTreeNode 12 85 11 [1,6,0,0,0,4,0,8,9,3,2] [10] [] t105942 = true := by
  decide +kernel
def t105941 : CertTree := (.conflictDup 5 7 8 10)
theorem t105941_ok : checkTreeNode 12 85 11 [1,6,0,0,0,4,9,8,10,3,2] [] [] t105941 = true := by
  decide +kernel
def t105940 : CertTree := (.branch false t145388 [(2,t145389),(3,t145390),(8,t145391)])
theorem t105940_ok : checkTreeNode 12 85 11 [1,6,0,0,10,4,9,8,0,3,2] [] [] t105940 = true := by
  dsimp only [t105940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145388_ok,t145389_ok,t145390_ok,t145391_ok]
  decide +kernel
def t105939 : CertTree := (.branch false t145384 [(2,t145385),(4,t145386),(8,t145387)])
theorem t105939_ok : checkTreeNode 12 85 11 [1,6,0,10,0,4,9,8,0,3,2] [] [] t105939 = true := by
  dsimp only [t105939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145384_ok,t145385_ok,t145386_ok,t145387_ok]
  decide +kernel
def t105938 : CertTree := (.conflictDup 0 3 6 8)
theorem t105938_ok : checkTreeNode 12 85 11 [1,6,10,0,0,4,9,8,0,3,2] [] [] t105938 = true := by
  decide +kernel
def t105937 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t105937_ok : checkTreeNode 12 85 11 [1,6,0,0,0,4,9,8,0,3,2] [10] [] t105937 = true := by
  decide +kernel
def t105936 : CertTree := (.conflictDup 4 6 8 10)
theorem t105936_ok : checkTreeNode 12 85 11 [1,6,0,0,9,4,0,8,10,3,2] [] [] t105936 = true := by
  decide +kernel
def t105935 : CertTree := (.branch false t145380 [(2,t145381),(3,t145382),(8,t145383)])
theorem t105935_ok : checkTreeNode 12 85 11 [1,6,0,0,9,4,10,8,0,3,2] [] [] t105935 = true := by
  dsimp only [t105935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145380_ok,t145381_ok,t145382_ok,t145383_ok]
  decide +kernel
def t105934 : CertTree := (.branch false t145376 [(2,t145377),(6,t145378),(8,t145379)])
theorem t105934_ok : checkTreeNode 12 85 11 [1,6,0,10,9,4,0,8,0,3,2] [] [] t105934 = true := by
  dsimp only [t105934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145376_ok,t145377_ok,t145378_ok,t145379_ok]
  decide +kernel
def t105933 : CertTree := (.branch false t145372 [(3,t145373),(6,t145374),(8,t145375)])
theorem t105933_ok : checkTreeNode 12 85 11 [1,6,10,0,9,4,0,8,0,3,2] [] [] t105933 = true := by
  dsimp only [t105933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145372_ok,t145373_ok,t145374_ok,t145375_ok]
  decide +kernel
def t105932 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t105932_ok : checkTreeNode 12 85 11 [1,6,0,0,9,4,0,8,0,3,2] [10] [] t105932 = true := by
  decide +kernel
def t105931 : CertTree := (.branch false t145368 [(2,t145369),(4,t145370),(6,t145371)])
theorem t105931_ok : checkTreeNode 12 85 11 [1,6,0,9,0,4,0,8,10,3,2] [] [] t105931 = true := by
  dsimp only [t105931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145368_ok,t145369_ok,t145370_ok,t145371_ok]
  decide +kernel
def t105930 : CertTree := (.branch false t145364 [(2,t145365),(4,t145366),(8,t145367)])
theorem t105930_ok : checkTreeNode 12 85 11 [1,6,0,9,0,4,10,8,0,3,2] [] [] t105930 = true := by
  dsimp only [t105930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145364_ok,t145365_ok,t145366_ok,t145367_ok]
  decide +kernel
def t105929 : CertTree := (.branch false t145360 [(2,t145361),(6,t145362),(8,t145363)])
theorem t105929_ok : checkTreeNode 12 85 11 [1,6,0,9,10,4,0,8,0,3,2] [] [] t105929 = true := by
  dsimp only [t105929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145360_ok,t145361_ok,t145362_ok,t145363_ok]
  decide +kernel
def t105928 : CertTree := (.branch false t145356 [(4,t145357),(6,t145358),(8,t145359)])
theorem t105928_ok : checkTreeNode 12 85 11 [1,6,10,9,0,4,0,8,0,3,2] [] [] t105928 = true := by
  dsimp only [t105928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145356_ok,t145357_ok,t145358_ok,t145359_ok]
  decide +kernel
def t105927 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105927_ok : checkTreeNode 12 85 11 [1,6,0,9,0,4,0,8,0,3,2] [10] [] t105927 = true := by
  decide +kernel
def t105926 : CertTree := (.conflictDup 1 3 8 11)
theorem t105926_ok : checkTreeNode 12 85 11 [1,6,9,0,0,4,0,8,10,3,2] [] [] t105926 = true := by
  decide +kernel
def t105925 : CertTree := (.branch false t145352 [(3,t145353),(4,t145354),(8,t145355)])
theorem t105925_ok : checkTreeNode 12 85 11 [1,6,9,0,0,4,10,8,0,3,2] [] [] t105925 = true := by
  dsimp only [t105925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145352_ok,t145353_ok,t145354_ok,t145355_ok]
  decide +kernel
def t105924 : CertTree := (.branch false t145348 [(3,t145349),(6,t145350),(8,t145351)])
theorem t105924_ok : checkTreeNode 12 85 11 [1,6,9,0,10,4,0,8,0,3,2] [] [] t105924 = true := by
  dsimp only [t105924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145348_ok,t145349_ok,t145350_ok,t145351_ok]
  decide +kernel
def t105923 : CertTree := (.branch false t145344 [(4,t145345),(6,t145346),(8,t145347)])
theorem t105923_ok : checkTreeNode 12 85 11 [1,6,9,10,0,4,0,8,0,3,2] [] [] t105923 = true := by
  dsimp only [t105923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145344_ok,t145345_ok,t145346_ok,t145347_ok]
  decide +kernel
def t105922 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t105922_ok : checkTreeNode 12 85 11 [1,6,9,0,0,4,0,8,0,3,2] [10] [] t105922 = true := by
  decide +kernel
def t105921 : CertTree := (.dual 10000 [(667,p 0x44f24418820c2),(666,p 0x3cd24418820c2),(667,p 0x34b1c318818c2)] [])
theorem t105921_ok : checkTreeNode 12 85 11 [1,6,0,0,0,4,8,9,10,3,2] [] [] t105921 = true := by
  decide +kernel
def t105920 : CertTree := (.branch false t145340 [(2,t145341),(3,t145342),(8,t145343)])
theorem t105920_ok : checkTreeNode 12 85 11 [1,6,0,0,10,4,8,9,0,3,2] [] [] t105920 = true := by
  dsimp only [t105920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145340_ok,t145341_ok,t145342_ok,t145343_ok]
  decide +kernel
def t105919 : CertTree := (.branch false t145336 [(2,t145337),(4,t145338),(8,t145339)])
theorem t105919_ok : checkTreeNode 12 85 11 [1,6,0,10,0,4,8,9,0,3,2] [] [] t105919 = true := by
  dsimp only [t105919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145336_ok,t145337_ok,t145338_ok,t145339_ok]
  decide +kernel
def t105918 : CertTree := (.conflictDup 0 3 6 8)
theorem t105918_ok : checkTreeNode 12 85 11 [1,6,10,0,0,4,8,9,0,3,2] [] [] t105918 = true := by
  decide +kernel
def t105917 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t105917_ok : checkTreeNode 12 85 11 [1,6,0,0,0,4,8,9,0,3,2] [10] [] t105917 = true := by
  decide +kernel
def t105916 : CertTree := (.conflictDup 4 6 8 10)
theorem t105916_ok : checkTreeNode 12 85 11 [1,6,0,0,9,4,8,0,10,3,2] [] [] t105916 = true := by
  decide +kernel
def t105915 : CertTree := (.branch false t145332 [(2,t145333),(3,t145334),(8,t145335)])
theorem t105915_ok : checkTreeNode 12 85 11 [1,6,0,0,9,4,8,10,0,3,2] [] [] t105915 = true := by
  dsimp only [t105915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145332_ok,t145333_ok,t145334_ok,t145335_ok]
  decide +kernel
def t105914 : CertTree := (.branch false t145328 [(2,t145329),(7,t145330),(8,t145331)])
theorem t105914_ok : checkTreeNode 12 85 11 [1,6,0,10,9,4,8,0,0,3,2] [] [] t105914 = true := by
  dsimp only [t105914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145328_ok,t145329_ok,t145330_ok,t145331_ok]
  decide +kernel
def t105913 : CertTree := (.branch false t145324 [(3,t145325),(7,t145326),(8,t145327)])
theorem t105913_ok : checkTreeNode 12 85 11 [1,6,10,0,9,4,8,0,0,3,2] [] [] t105913 = true := by
  dsimp only [t105913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145324_ok,t145325_ok,t145326_ok,t145327_ok]
  decide +kernel
def t105912 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t105912_ok : checkTreeNode 12 85 11 [1,6,0,0,9,4,8,0,0,3,2] [10] [] t105912 = true := by
  decide +kernel
def t105911 : CertTree := (.branch false t145320 [(2,t145321),(4,t145322),(7,t145323)])
theorem t105911_ok : checkTreeNode 12 85 11 [1,6,0,9,0,4,8,0,10,3,2] [] [] t105911 = true := by
  dsimp only [t105911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145320_ok,t145321_ok,t145322_ok,t145323_ok]
  decide +kernel
def t105910 : CertTree := (.branch false t145316 [(2,t145317),(4,t145318),(8,t145319)])
theorem t105910_ok : checkTreeNode 12 85 11 [1,6,0,9,0,4,8,10,0,3,2] [] [] t105910 = true := by
  dsimp only [t105910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145316_ok,t145317_ok,t145318_ok,t145319_ok]
  decide +kernel
def t105909 : CertTree := (.branch false t145312 [(2,t145313),(7,t145314),(8,t145315)])
theorem t105909_ok : checkTreeNode 12 85 11 [1,6,0,9,10,4,8,0,0,3,2] [] [] t105909 = true := by
  dsimp only [t105909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145312_ok,t145313_ok,t145314_ok,t145315_ok]
  decide +kernel
def t105908 : CertTree := (.branch false t145308 [(4,t145309),(7,t145310),(8,t145311)])
theorem t105908_ok : checkTreeNode 12 85 11 [1,6,10,9,0,4,8,0,0,3,2] [] [] t105908 = true := by
  dsimp only [t105908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145308_ok,t145309_ok,t145310_ok,t145311_ok]
  decide +kernel
def t105907 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t105907_ok : checkTreeNode 12 85 11 [1,6,0,9,0,4,8,0,0,3,2] [10] [] t105907 = true := by
  decide +kernel
def t105906 : CertTree := (.conflictDup 1 3 8 11)
theorem t105906_ok : checkTreeNode 12 85 11 [1,6,9,0,0,4,8,0,10,3,2] [] [] t105906 = true := by
  decide +kernel
def t105905 : CertTree := (.branch false t145304 [(3,t145305),(4,t145306),(8,t145307)])
theorem t105905_ok : checkTreeNode 12 85 11 [1,6,9,0,0,4,8,10,0,3,2] [] [] t105905 = true := by
  dsimp only [t105905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145304_ok,t145305_ok,t145306_ok,t145307_ok]
  decide +kernel
def t105904 : CertTree := (.branch false t145300 [(3,t145301),(7,t145302),(8,t145303)])
theorem t105904_ok : checkTreeNode 12 85 11 [1,6,9,0,10,4,8,0,0,3,2] [] [] t105904 = true := by
  dsimp only [t105904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145300_ok,t145301_ok,t145302_ok,t145303_ok]
  decide +kernel
def t105903 : CertTree := (.branch false t145296 [(4,t145297),(7,t145298),(8,t145299)])
theorem t105903_ok : checkTreeNode 12 85 11 [1,6,9,10,0,4,8,0,0,3,2] [] [] t105903 = true := by
  dsimp only [t105903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145296_ok,t145297_ok,t145298_ok,t145299_ok]
  decide +kernel
def t105902 : CertTree := (.dual 48 [(2,p 0xbae5a0e25062278c41852082902),(1,p 0xbae4a0e21061e68a41842082102),(2,p 0xbae420e21061e68841842082102),(3,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t105902_ok : checkTreeNode 12 85 11 [1,6,9,0,0,4,8,0,0,3,2] [10] [] t105902 = true := by
  decide +kernel
def t105901 : CertTree := (.branch false t145292 [(2,t145293),(3,t145294),(6,t145295)])
theorem t105901_ok : checkTreeNode 12 85 11 [1,6,0,0,8,4,0,9,10,3,2] [] [] t105901 = true := by
  dsimp only [t105901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145292_ok,t145293_ok,t145294_ok,t145295_ok]
  decide +kernel
def t105900 : CertTree := (.branch false t145288 [(2,t145289),(3,t145290),(8,t145291)])
theorem t105900_ok : checkTreeNode 12 85 11 [1,6,0,0,8,4,10,9,0,3,2] [] [] t105900 = true := by
  dsimp only [t105900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145288_ok,t145289_ok,t145290_ok,t145291_ok]
  decide +kernel
def t105899 : CertTree := (.branch false t145284 [(2,t145285),(6,t145286),(8,t145287)])
theorem t105899_ok : checkTreeNode 12 85 11 [1,6,0,10,8,4,0,9,0,3,2] [] [] t105899 = true := by
  dsimp only [t105899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145284_ok,t145285_ok,t145286_ok,t145287_ok]
  decide +kernel
def t105898 : CertTree := (.branch false t145280 [(3,t145281),(6,t145282),(8,t145283)])
theorem t105898_ok : checkTreeNode 12 85 11 [1,6,10,0,8,4,0,9,0,3,2] [] [] t105898 = true := by
  dsimp only [t105898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145280_ok,t145281_ok,t145282_ok,t145283_ok]
  decide +kernel
def t105897 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t105897_ok : checkTreeNode 12 85 11 [1,6,0,0,8,4,0,9,0,3,2] [10] [] t105897 = true := by
  decide +kernel
def t105896 : CertTree := (.conflictDup 5 7 8 10)
theorem t105896_ok : checkTreeNode 12 85 11 [1,6,0,0,8,4,9,0,10,3,2] [] [] t105896 = true := by
  decide +kernel
def t105895 : CertTree := (.branch false t145276 [(2,t145277),(3,t145278),(8,t145279)])
theorem t105895_ok : checkTreeNode 12 85 11 [1,6,0,0,8,4,9,10,0,3,2] [] [] t105895 = true := by
  dsimp only [t105895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145276_ok,t145277_ok,t145278_ok,t145279_ok]
  decide +kernel
def t105894 : CertTree := (.branch false t145272 [(2,t145273),(7,t145274),(8,t145275)])
theorem t105894_ok : checkTreeNode 12 85 11 [1,6,0,10,8,4,9,0,0,3,2] [] [] t105894 = true := by
  dsimp only [t105894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145272_ok,t145273_ok,t145274_ok,t145275_ok]
  decide +kernel
def t105893 : CertTree := (.branch false t145268 [(3,t145269),(7,t145270),(8,t145271)])
theorem t105893_ok : checkTreeNode 12 85 11 [1,6,10,0,8,4,9,0,0,3,2] [] [] t105893 = true := by
  dsimp only [t105893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145268_ok,t145269_ok,t145270_ok,t145271_ok]
  decide +kernel
def t105892 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t105892_ok : checkTreeNode 12 85 11 [1,6,0,0,8,4,9,0,0,3,2] [10] [] t105892 = true := by
  decide +kernel
def t105891 : CertTree := (.branch false t145264 [(2,t145265),(6,t145266),(7,t145267)])
theorem t105891_ok : checkTreeNode 12 85 11 [1,6,0,9,8,4,0,0,10,3,2] [] [] t105891 = true := by
  dsimp only [t105891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145264_ok,t145265_ok,t145266_ok,t145267_ok]
  decide +kernel
def t105890 : CertTree := (.branch false t145260 [(2,t145261),(6,t145262),(8,t145263)])
theorem t105890_ok : checkTreeNode 12 85 11 [1,6,0,9,8,4,0,10,0,3,2] [] [] t105890 = true := by
  dsimp only [t105890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145260_ok,t145261_ok,t145262_ok,t145263_ok]
  decide +kernel
def t105889 : CertTree := (.branch false t145256 [(2,t145257),(7,t145258),(8,t145259)])
theorem t105889_ok : checkTreeNode 12 85 11 [1,6,0,9,8,4,10,0,0,3,2] [] [] t105889 = true := by
  dsimp only [t105889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145256_ok,t145257_ok,t145258_ok,t145259_ok]
  decide +kernel
def t105888 : CertTree := (.conflictDup 0 3 3 5)
theorem t105888_ok : checkTreeNode 12 85 11 [1,6,10,9,8,4,0,0,0,3,2] [] [] t105888 = true := by
  decide +kernel
def t105887 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t105887_ok : checkTreeNode 12 85 11 [1,6,0,9,8,4,0,0,0,3,2] [10] [] t105887 = true := by
  decide +kernel
def t105886 : CertTree := (.conflictDup 1 3 8 11)
theorem t105886_ok : checkTreeNode 12 85 11 [1,6,9,0,8,4,0,0,10,3,2] [] [] t105886 = true := by
  decide +kernel
def t105885 : CertTree := (.branch false t145252 [(3,t145253),(6,t145254),(8,t145255)])
theorem t105885_ok : checkTreeNode 12 85 11 [1,6,9,0,8,4,0,10,0,3,2] [] [] t105885 = true := by
  dsimp only [t105885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145252_ok,t145253_ok,t145254_ok,t145255_ok]
  decide +kernel
def t105884 : CertTree := (.branch false t145248 [(3,t145249),(7,t145250),(8,t145251)])
theorem t105884_ok : checkTreeNode 12 85 11 [1,6,9,0,8,4,10,0,0,3,2] [] [] t105884 = true := by
  dsimp only [t105884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145248_ok,t145249_ok,t145250_ok,t145251_ok]
  decide +kernel
def t105883 : CertTree := (.branch false t145244 [(6,t145245),(7,t145246),(8,t145247)])
theorem t105883_ok : checkTreeNode 12 85 11 [1,6,9,10,8,4,0,0,0,3,2] [] [] t105883 = true := by
  dsimp only [t105883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145244_ok,t145245_ok,t145246_ok,t145247_ok]
  decide +kernel
def t105882 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t105882_ok : checkTreeNode 12 85 11 [1,6,9,0,8,4,0,0,0,3,2] [10] [] t105882 = true := by
  decide +kernel
def t68009 : CertTree := (.branch false t105942 [(2,t105943),(3,t105944),(4,t105945),(6,t105946)])
theorem t68009_ok : checkTreeNode 12 85 10 [1,6,0,0,0,4,0,8,9,3,2] [] [] t68009 = true := by
  dsimp only [t68009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105942_ok,t105943_ok,t105944_ok,t105945_ok,t105946_ok]
  decide +kernel
def t68008 : CertTree := (.branch false t105937 [(2,t105938),(3,t105939),(4,t105940),(8,t105941)])
theorem t68008_ok : checkTreeNode 12 85 10 [1,6,0,0,0,4,9,8,0,3,2] [] [] t68008 = true := by
  dsimp only [t68008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105937_ok,t105938_ok,t105939_ok,t105940_ok,t105941_ok]
  decide +kernel
def t68007 : CertTree := (.branch false t105932 [(2,t105933),(3,t105934),(6,t105935),(8,t105936)])
theorem t68007_ok : checkTreeNode 12 85 10 [1,6,0,0,9,4,0,8,0,3,2] [] [] t68007 = true := by
  dsimp only [t68007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105932_ok,t105933_ok,t105934_ok,t105935_ok,t105936_ok]
  decide +kernel
def t68006 : CertTree := (.branch false t105927 [(2,t105928),(4,t105929),(6,t105930),(8,t105931)])
theorem t68006_ok : checkTreeNode 12 85 10 [1,6,0,9,0,4,0,8,0,3,2] [] [] t68006 = true := by
  dsimp only [t68006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105927_ok,t105928_ok,t105929_ok,t105930_ok,t105931_ok]
  decide +kernel
def t68005 : CertTree := (.branch false t105922 [(3,t105923),(4,t105924),(6,t105925),(8,t105926)])
theorem t68005_ok : checkTreeNode 12 85 10 [1,6,9,0,0,4,0,8,0,3,2] [] [] t68005 = true := by
  dsimp only [t68005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105922_ok,t105923_ok,t105924_ok,t105925_ok,t105926_ok]
  decide +kernel
def t68004 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t68004_ok : checkTreeNode 12 85 10 [1,6,0,0,0,4,0,8,0,3,2] [9] [] t68004 = true := by
  decide +kernel
def t68003 : CertTree := (.conflictDup 5 7 8 10)
theorem t68003_ok : checkTreeNode 12 85 10 [1,6,0,0,0,4,8,0,9,3,2] [] [] t68003 = true := by
  decide +kernel
def t68002 : CertTree := (.branch false t105917 [(2,t105918),(3,t105919),(4,t105920),(8,t105921)])
theorem t68002_ok : checkTreeNode 12 85 10 [1,6,0,0,0,4,8,9,0,3,2] [] [] t68002 = true := by
  dsimp only [t68002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105917_ok,t105918_ok,t105919_ok,t105920_ok,t105921_ok]
  decide +kernel
def t68001 : CertTree := (.branch false t105912 [(2,t105913),(3,t105914),(7,t105915),(8,t105916)])
theorem t68001_ok : checkTreeNode 12 85 10 [1,6,0,0,9,4,8,0,0,3,2] [] [] t68001 = true := by
  dsimp only [t68001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105912_ok,t105913_ok,t105914_ok,t105915_ok,t105916_ok]
  decide +kernel
def t68000 : CertTree := (.branch false t105907 [(2,t105908),(4,t105909),(7,t105910),(8,t105911)])
theorem t68000_ok : checkTreeNode 12 85 10 [1,6,0,9,0,4,8,0,0,3,2] [] [] t68000 = true := by
  dsimp only [t68000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105907_ok,t105908_ok,t105909_ok,t105910_ok,t105911_ok]
  decide +kernel
def t67999 : CertTree := (.branch false t105902 [(3,t105903),(4,t105904),(7,t105905),(8,t105906)])
theorem t67999_ok : checkTreeNode 12 85 10 [1,6,9,0,0,4,8,0,0,3,2] [] [] t67999 = true := by
  dsimp only [t67999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105902_ok,t105903_ok,t105904_ok,t105905_ok,t105906_ok]
  decide +kernel
def t67998 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t67998_ok : checkTreeNode 12 85 10 [1,6,0,0,0,4,8,0,0,3,2] [9] [] t67998 = true := by
  decide +kernel
def t67997 : CertTree := (.conflictDup 4 6 8 10)
theorem t67997_ok : checkTreeNode 12 85 10 [1,6,0,0,8,4,0,0,9,3,2] [] [] t67997 = true := by
  decide +kernel
def t67996 : CertTree := (.branch false t105897 [(2,t105898),(3,t105899),(6,t105900),(8,t105901)])
theorem t67996_ok : checkTreeNode 12 85 10 [1,6,0,0,8,4,0,9,0,3,2] [] [] t67996 = true := by
  dsimp only [t67996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105897_ok,t105898_ok,t105899_ok,t105900_ok,t105901_ok]
  decide +kernel
def t67995 : CertTree := (.branch false t105892 [(2,t105893),(3,t105894),(7,t105895),(8,t105896)])
theorem t67995_ok : checkTreeNode 12 85 10 [1,6,0,0,8,4,9,0,0,3,2] [] [] t67995 = true := by
  dsimp only [t67995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105892_ok,t105893_ok,t105894_ok,t105895_ok,t105896_ok]
  decide +kernel
def t67994 : CertTree := (.branch false t105887 [(2,t105888),(6,t105889),(7,t105890),(8,t105891)])
theorem t67994_ok : checkTreeNode 12 85 10 [1,6,0,9,8,4,0,0,0,3,2] [] [] t67994 = true := by
  dsimp only [t67994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105887_ok,t105888_ok,t105889_ok,t105890_ok,t105891_ok]
  decide +kernel
def t67993 : CertTree := (.branch false t105882 [(3,t105883),(6,t105884),(7,t105885),(8,t105886)])
theorem t67993_ok : checkTreeNode 12 85 10 [1,6,9,0,8,4,0,0,0,3,2] [] [] t67993 = true := by
  dsimp only [t67993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105882_ok,t105883_ok,t105884_ok,t105885_ok,t105886_ok]
  decide +kernel
def t67992 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t67992_ok : checkTreeNode 12 85 10 [1,6,0,0,8,4,0,0,0,3,2] [9] [] t67992 = true := by
  decide +kernel
def t36537 : CertTree := (.branch false t68004 [(2,t68005),(3,t68006),(4,t68007),(6,t68008),(8,t68009)])
theorem t36537_ok : checkTreeNode 12 85 9 [1,6,0,0,0,4,0,8,0,3,2] [] [] t36537 = true := by
  dsimp only [t36537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68004_ok,t68005_ok,t68006_ok,t68007_ok,t68008_ok,t68009_ok]
  decide +kernel
def t36536 : CertTree := (.branch false t67998 [(2,t67999),(3,t68000),(4,t68001),(7,t68002),(8,t68003)])
theorem t36536_ok : checkTreeNode 12 85 9 [1,6,0,0,0,4,8,0,0,3,2] [] [] t36536 = true := by
  dsimp only [t36536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67998_ok,t67999_ok,t68000_ok,t68001_ok,t68002_ok,t68003_ok]
  decide +kernel
def t36535 : CertTree := (.branch false t67992 [(2,t67993),(3,t67994),(6,t67995),(7,t67996),(8,t67997)])
theorem t36535_ok : checkTreeNode 12 85 9 [1,6,0,0,8,4,0,0,0,3,2] [] [] t36535 = true := by
  dsimp only [t36535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67992_ok,t67993_ok,t67994_ok,t67995_ok,t67996_ok,t67997_ok]
  decide +kernel
end Pure12L85
