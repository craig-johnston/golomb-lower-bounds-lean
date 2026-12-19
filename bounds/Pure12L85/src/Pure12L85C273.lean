import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210549 : CertTree := (.conflictDup 5 8 8 10)
theorem t210549_ok : checkTreeNode 12 85 17 [1,10,3,0,9,8,7,5,16,4,2] [] [] t210549 = true := by
  decide +kernel
def t210548 : CertTree := (.conflictDup 1 4 4 8)
theorem t210548_ok : checkTreeNode 12 85 17 [1,10,3,16,9,8,7,5,0,4,2] [] [] t210548 = true := by
  decide +kernel
def t210547 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210547_ok : checkTreeNode 12 85 17 [1,10,3,0,9,8,7,5,0,4,2] [16] [] t210547 = true := by
  decide +kernel
def t210546 : CertTree := (.conflictDup 4 6 8 10)
theorem t210546_ok : checkTreeNode 12 85 17 [1,8,3,14,7,13,10,5,16,4,2] [] [] t210546 = true := by
  decide +kernel
def t210545 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210545_ok : checkTreeNode 12 85 17 [1,8,3,14,7,13,10,5,0,4,2] [16] [] t210545 = true := by
  decide +kernel
def t209183 : CertTree := (.branch false t210547 [(3,t210548),(8,t210549)])
theorem t209183_ok : checkTreeNode 12 85 16 [1,10,3,0,9,8,7,5,0,4,2] [] [] t209183 = true := by
  dsimp only [t209183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210547_ok,t210548_ok,t210549_ok]
  decide +kernel
def t209182 : CertTree := (.conflictDup 5 8 8 11)
theorem t209182_ok : checkTreeNode 12 85 16 [1,10,3,0,8,9,7,5,15,4,2] [] [] t209182 = true := by
  decide +kernel
def t209181 : CertTree := (.conflictDup 0 4 4 8)
theorem t209181_ok : checkTreeNode 12 85 16 [1,10,3,15,8,9,7,5,0,4,2] [] [] t209181 = true := by
  decide +kernel
def t209180 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209180_ok : checkTreeNode 12 85 16 [1,10,3,0,8,9,7,5,0,4,2] [15] [] t209180 = true := by
  decide +kernel
def t209179 : CertTree := (.branch false t210545 [(8,t210546)])
theorem t209179_ok : checkTreeNode 12 85 16 [1,8,3,14,7,13,10,5,0,4,2] [] [] t209179 = true := by
  dsimp only [t209179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210545_ok,t210546_ok]
  decide +kernel
def t204882 : CertTree := (.advance 5 7 t209183)
theorem t204882_ok : checkTreeNode 12 85 15 [1,10,3,0,9,8,7,5,0,4,2] [] [] t204882 = true := by
  dsimp only [t204882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209183_ok]
  decide +kernel
def t204881 : CertTree := (.branch false t209180 [(3,t209181),(8,t209182)])
theorem t204881_ok : checkTreeNode 12 85 15 [1,10,3,0,8,9,7,5,0,4,2] [] [] t204881 = true := by
  dsimp only [t204881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209180_ok,t209181_ok,t209182_ok]
  decide +kernel
def t204880 : CertTree := (.conflictDup 5 7 8 10)
theorem t204880_ok : checkTreeNode 12 85 15 [1,9,3,0,8,7,11,5,14,4,2] [] [] t204880 = true := by
  decide +kernel
def t204879 : CertTree := (.conflictDup 1 4 4 7)
theorem t204879_ok : checkTreeNode 12 85 15 [1,9,3,14,8,7,11,5,0,4,2] [] [] t204879 = true := by
  decide +kernel
def t204878 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204878_ok : checkTreeNode 12 85 15 [1,9,3,0,8,7,11,5,0,4,2] [14] [] t204878 = true := by
  decide +kernel
def t204877 : CertTree := (.conflictDup 4 6 8 11)
theorem t204877_ok : checkTreeNode 12 85 15 [1,8,3,0,13,7,10,5,14,4,2] [] [] t204877 = true := by
  decide +kernel
def t204876 : CertTree := (.conflictDup 2 4 5 7)
theorem t204876_ok : checkTreeNode 12 85 15 [1,8,3,14,13,7,10,5,0,4,2] [] [] t204876 = true := by
  decide +kernel
def t204875 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204875_ok : checkTreeNode 12 85 15 [1,8,3,0,13,7,10,5,0,4,2] [14] [] t204875 = true := by
  decide +kernel
def t204874 : CertTree := (.conflictDup 5 7 8 11)
theorem t204874_ok : checkTreeNode 12 85 15 [1,8,3,0,10,7,13,5,14,4,2] [] [] t204874 = true := by
  decide +kernel
def t204873 : CertTree := (.conflictDup 1 4 5 8)
theorem t204873_ok : checkTreeNode 12 85 15 [1,8,3,14,10,7,13,5,0,4,2] [] [] t204873 = true := by
  decide +kernel
def t204872 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204872_ok : checkTreeNode 12 85 15 [1,8,3,0,10,7,13,5,0,4,2] [14] [] t204872 = true := by
  decide +kernel
def t204871 : CertTree := (.conflictDup 0 4 7 11)
theorem t204871_ok : checkTreeNode 12 85 15 [1,8,3,13,10,7,0,5,14,4,2] [] [] t204871 = true := by
  decide +kernel
def t204870 : CertTree := (.conflictDup 2 5 5 8)
theorem t204870_ok : checkTreeNode 12 85 15 [1,8,3,13,10,7,14,5,0,4,2] [] [] t204870 = true := by
  decide +kernel
def t204869 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t204869_ok : checkTreeNode 12 85 15 [1,8,3,13,10,7,0,5,0,4,2] [14] [] t204869 = true := by
  decide +kernel
def t204868 : CertTree := (.conflictDup 5 7 7 9)
theorem t204868_ok : checkTreeNode 12 85 15 [1,9,3,0,7,8,11,5,14,4,2] [] [] t204868 = true := by
  decide +kernel
def t204867 : CertTree := (.conflictDup 2 5 5 8)
theorem t204867_ok : checkTreeNode 12 85 15 [1,9,3,14,7,8,11,5,0,4,2] [] [] t204867 = true := by
  decide +kernel
def t204866 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204866_ok : checkTreeNode 12 85 15 [1,9,3,0,7,8,11,5,0,4,2] [14] [] t204866 = true := by
  decide +kernel
def t204865 : CertTree := (.conflictDup 5 7 7 11)
theorem t204865_ok : checkTreeNode 12 85 15 [1,8,3,0,7,14,10,5,13,4,2] [] [] t204865 = true := by
  decide +kernel
def t204864 : CertTree := (.conflictDup 2 4 8 10)
theorem t204864_ok : checkTreeNode 12 85 15 [1,8,3,14,7,0,10,5,13,4,2] [] [] t204864 = true := by
  decide +kernel
def t204863 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t204863_ok : checkTreeNode 12 85 15 [1,8,3,0,7,0,10,5,13,4,2] [14] [] t204863 = true := by
  decide +kernel
def t204862 : CertTree := (.conflictDup 4 6 8 11)
theorem t204862_ok : checkTreeNode 12 85 15 [1,8,3,0,7,13,10,5,14,4,2] [] [] t204862 = true := by
  decide +kernel
def t204861 : CertTree := (.advance 6 8 t209179)
theorem t204861_ok : checkTreeNode 12 85 15 [1,8,3,14,7,13,10,5,0,4,2] [] [] t204861 = true := by
  dsimp only [t204861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209179_ok]
  decide +kernel
def t204860 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204860_ok : checkTreeNode 12 85 15 [1,8,3,0,7,13,10,5,0,4,2] [14] [] t204860 = true := by
  decide +kernel
def t204859 : CertTree := (.conflictDup 3 5 8 11)
theorem t204859_ok : checkTreeNode 12 85 15 [1,8,3,13,7,0,10,5,14,4,2] [] [] t204859 = true := by
  decide +kernel
def t204858 : CertTree := (.conflictDup 1 4 5 7)
theorem t204858_ok : checkTreeNode 12 85 15 [1,8,3,13,7,14,10,5,0,4,2] [] [] t204858 = true := by
  decide +kernel
def t204857 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t204857_ok : checkTreeNode 12 85 15 [1,8,3,13,7,0,10,5,0,4,2] [14] [] t204857 = true := by
  decide +kernel
def t204856 : CertTree := (.conflictDup 6 8 8 10)
theorem t204856_ok : checkTreeNode 12 85 15 [1,8,3,0,7,10,13,5,14,4,2] [] [] t204856 = true := by
  decide +kernel
def t204855 : CertTree := (.conflictDup 2 4 4 6)
theorem t204855_ok : checkTreeNode 12 85 15 [1,8,3,14,7,10,13,5,0,4,2] [] [] t204855 = true := by
  decide +kernel
def t204854 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204854_ok : checkTreeNode 12 85 15 [1,8,3,0,7,10,13,5,0,4,2] [14] [] t204854 = true := by
  decide +kernel
def t204853 : CertTree := (.conflictDup 3 5 8 11)
theorem t204853_ok : checkTreeNode 12 85 15 [1,8,3,13,7,10,0,5,14,4,2] [] [] t204853 = true := by
  decide +kernel
def t204852 : CertTree := (.conflictDup 1 4 5 7)
theorem t204852_ok : checkTreeNode 12 85 15 [1,8,3,13,7,10,14,5,0,4,2] [] [] t204852 = true := by
  decide +kernel
def t204851 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t204851_ok : checkTreeNode 12 85 15 [1,8,3,13,7,10,0,5,0,4,2] [14] [] t204851 = true := by
  decide +kernel
def t193786 : CertTree := (.advance 0 3 t204882)
theorem t193786_ok : checkTreeNode 12 85 14 [1,10,3,0,9,8,7,5,0,4,2] [] [] t193786 = true := by
  dsimp only [t193786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204882_ok]
  decide +kernel
def t193785 : CertTree := (.advance 0 3 t204881)
theorem t193785_ok : checkTreeNode 12 85 14 [1,10,3,0,8,9,7,5,0,4,2] [] [] t193785 = true := by
  dsimp only [t193785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204881_ok]
  decide +kernel
def t193784 : CertTree := (.branch false t204878 [(3,t204879),(8,t204880)])
theorem t193784_ok : checkTreeNode 12 85 14 [1,9,3,0,8,7,11,5,0,4,2] [] [] t193784 = true := by
  dsimp only [t193784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204878_ok,t204879_ok,t204880_ok]
  decide +kernel
def t193783 : CertTree := (.conflictDup 5 7 8 10)
theorem t193783_ok : checkTreeNode 12 85 14 [1,8,3,0,0,7,10,5,13,4,2] [] [] t193783 = true := by
  decide +kernel
def t193782 : CertTree := (.branch false t204875 [(3,t204876),(8,t204877)])
theorem t193782_ok : checkTreeNode 12 85 14 [1,8,3,0,13,7,10,5,0,4,2] [] [] t193782 = true := by
  dsimp only [t193782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204875_ok,t204876_ok,t204877_ok]
  decide +kernel
def t193781 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t193781_ok : checkTreeNode 12 85 14 [1,8,3,13,0,7,10,5,0,4,2] [] [] t193781 = true := by
  decide +kernel
def t193780 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t193780_ok : checkTreeNode 12 85 14 [1,8,3,0,0,7,10,5,0,4,2] [13] [] t193780 = true := by
  decide +kernel
def t193779 : CertTree := (.conflictDup 4 6 8 10)
theorem t193779_ok : checkTreeNode 12 85 14 [1,8,3,0,10,7,0,5,13,4,2] [] [] t193779 = true := by
  decide +kernel
def t193778 : CertTree := (.branch false t204872 [(3,t204873),(8,t204874)])
theorem t193778_ok : checkTreeNode 12 85 14 [1,8,3,0,10,7,13,5,0,4,2] [] [] t193778 = true := by
  dsimp only [t193778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204872_ok,t204873_ok,t204874_ok]
  decide +kernel
def t193777 : CertTree := (.branch false t204869 [(6,t204870),(8,t204871)])
theorem t193777_ok : checkTreeNode 12 85 14 [1,8,3,13,10,7,0,5,0,4,2] [] [] t193777 = true := by
  dsimp only [t193777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204869_ok,t204870_ok,t204871_ok]
  decide +kernel
def t193776 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t193776_ok : checkTreeNode 12 85 14 [1,8,3,0,10,7,0,5,0,4,2] [13] [] t193776 = true := by
  decide +kernel
def t193775 : CertTree := (.branch false t204866 [(3,t204867),(8,t204868)])
theorem t193775_ok : checkTreeNode 12 85 14 [1,9,3,0,7,8,11,5,0,4,2] [] [] t193775 = true := by
  dsimp only [t193775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204866_ok,t204867_ok,t204868_ok]
  decide +kernel
def t193774 : CertTree := (.branch false t204863 [(3,t204864),(5,t204865)])
theorem t193774_ok : checkTreeNode 12 85 14 [1,8,3,0,7,0,10,5,13,4,2] [] [] t193774 = true := by
  dsimp only [t193774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204863_ok,t204864_ok,t204865_ok]
  decide +kernel
def t193773 : CertTree := (.branch false t204860 [(3,t204861),(8,t204862)])
theorem t193773_ok : checkTreeNode 12 85 14 [1,8,3,0,7,13,10,5,0,4,2] [] [] t193773 = true := by
  dsimp only [t193773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204860_ok,t204861_ok,t204862_ok]
  decide +kernel
def t193772 : CertTree := (.branch false t204857 [(5,t204858),(8,t204859)])
theorem t193772_ok : checkTreeNode 12 85 14 [1,8,3,13,7,0,10,5,0,4,2] [] [] t193772 = true := by
  dsimp only [t193772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204857_ok,t204858_ok,t204859_ok]
  decide +kernel
def t193771 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t193771_ok : checkTreeNode 12 85 14 [1,8,3,0,7,0,10,5,0,4,2] [13] [] t193771 = true := by
  decide +kernel
def t193770 : CertTree := (.conflictDup 4 6 8 10)
theorem t193770_ok : checkTreeNode 12 85 14 [1,8,3,0,7,10,0,5,13,4,2] [] [] t193770 = true := by
  decide +kernel
def t193769 : CertTree := (.branch false t204854 [(3,t204855),(8,t204856)])
theorem t193769_ok : checkTreeNode 12 85 14 [1,8,3,0,7,10,13,5,0,4,2] [] [] t193769 = true := by
  dsimp only [t193769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204854_ok,t204855_ok,t204856_ok]
  decide +kernel
def t193768 : CertTree := (.branch false t204851 [(6,t204852),(8,t204853)])
theorem t193768_ok : checkTreeNode 12 85 14 [1,8,3,13,7,10,0,5,0,4,2] [] [] t193768 = true := by
  dsimp only [t193768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204851_ok,t204852_ok,t204853_ok]
  decide +kernel
def t193767 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t193767_ok : checkTreeNode 12 85 14 [1,8,3,0,7,10,0,5,0,4,2] [13] [] t193767 = true := by
  decide +kernel
def t171688 : CertTree := (.advance 1 3 t193786)
theorem t171688_ok : checkTreeNode 12 85 13 [1,10,3,0,9,8,7,5,0,4,2] [] [] t171688 = true := by
  dsimp only [t171688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193786_ok]
  decide +kernel
def t171687 : CertTree := (.advance 1 3 t193785)
theorem t171687_ok : checkTreeNode 12 85 13 [1,10,3,0,8,9,7,5,0,4,2] [] [] t171687 = true := by
  dsimp only [t171687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193785_ok]
  decide +kernel
def t171686 : CertTree := (.advance 0 3 t193784)
theorem t171686_ok : checkTreeNode 12 85 13 [1,9,3,0,8,7,11,5,0,4,2] [] [] t171686 = true := by
  dsimp only [t171686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193784_ok]
  decide +kernel
def t171685 : CertTree := (.branch false t193780 [(3,t193781),(4,t193782),(8,t193783)])
theorem t171685_ok : checkTreeNode 12 85 13 [1,8,3,0,0,7,10,5,0,4,2] [] [] t171685 = true := by
  dsimp only [t171685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193780_ok,t193781_ok,t193782_ok,t193783_ok]
  decide +kernel
def t171684 : CertTree := (.branch false t193776 [(3,t193777),(6,t193778),(8,t193779)])
theorem t171684_ok : checkTreeNode 12 85 13 [1,8,3,0,10,7,0,5,0,4,2] [] [] t171684 = true := by
  dsimp only [t171684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193776_ok,t193777_ok,t193778_ok,t193779_ok]
  decide +kernel
def t171683 : CertTree := (.advance 0 3 t193775)
theorem t171683_ok : checkTreeNode 12 85 13 [1,9,3,0,7,8,11,5,0,4,2] [] [] t171683 = true := by
  dsimp only [t171683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193775_ok]
  decide +kernel
def t171682 : CertTree := (.branch false t193771 [(3,t193772),(5,t193773),(8,t193774)])
theorem t171682_ok : checkTreeNode 12 85 13 [1,8,3,0,7,0,10,5,0,4,2] [] [] t171682 = true := by
  dsimp only [t171682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193771_ok,t193772_ok,t193773_ok,t193774_ok]
  decide +kernel
def t171681 : CertTree := (.branch false t193767 [(3,t193768),(6,t193769),(8,t193770)])
theorem t171681_ok : checkTreeNode 12 85 13 [1,8,3,0,7,10,0,5,0,4,2] [] [] t171681 = true := by
  dsimp only [t171681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193767_ok,t193768_ok,t193769_ok,t193770_ok]
  decide +kernel
def t136967 : CertTree := (.advance 6 8 t171688)
theorem t136967_ok : checkTreeNode 12 85 12 [1,10,3,0,9,8,7,5,0,4,2] [] [] t136967 = true := by
  dsimp only [t136967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171688_ok]
  decide +kernel
def t136966 : CertTree := (.advance 6 8 t171687)
theorem t136966_ok : checkTreeNode 12 85 12 [1,10,3,0,8,9,7,5,0,4,2] [] [] t136966 = true := by
  dsimp only [t136966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171687_ok]
  decide +kernel
def t136965 : CertTree := (.conflictDup 4 6 8 10)
theorem t136965_ok : checkTreeNode 12 85 12 [1,9,3,0,8,7,0,5,11,4,2] [] [] t136965 = true := by
  decide +kernel
def t136964 : CertTree := (.advance 1 3 t171686)
theorem t136964_ok : checkTreeNode 12 85 12 [1,9,3,0,8,7,11,5,0,4,2] [] [] t136964 = true := by
  dsimp only [t136964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171686_ok]
  decide +kernel
def t136963 : CertTree := (.dual 6 [(1,p 0x2e5a5044839839ca)] [])
theorem t136963_ok : checkTreeNode 12 85 12 [1,9,3,11,8,7,0,5,0,4,2] [] [] t136963 = true := by
  decide +kernel
def t136962 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t136962_ok : checkTreeNode 12 85 12 [1,9,3,0,8,7,0,5,0,4,2] [11] [] t136962 = true := by
  decide +kernel
def t136961 : CertTree := (.advance 0 3 t171685)
theorem t136961_ok : checkTreeNode 12 85 12 [1,8,3,0,0,7,10,5,0,4,2] [] [] t136961 = true := by
  dsimp only [t136961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171685_ok]
  decide +kernel
def t136960 : CertTree := (.advance 0 3 t171684)
theorem t136960_ok : checkTreeNode 12 85 12 [1,8,3,0,10,7,0,5,0,4,2] [] [] t136960 = true := by
  dsimp only [t136960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171684_ok]
  decide +kernel
def t136959 : CertTree := (.conflictDup 4 6 8 10)
theorem t136959_ok : checkTreeNode 12 85 12 [1,9,3,0,7,8,0,5,11,4,2] [] [] t136959 = true := by
  decide +kernel
def t136958 : CertTree := (.advance 1 3 t171683)
theorem t136958_ok : checkTreeNode 12 85 12 [1,9,3,0,7,8,11,5,0,4,2] [] [] t136958 = true := by
  dsimp only [t136958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171683_ok]
  decide +kernel
def t136957 : CertTree := (.dual 6 [(1,p 0x5cb4a0890730739439c8)] [])
theorem t136957_ok : checkTreeNode 12 85 12 [1,9,3,11,7,8,0,5,0,4,2] [] [] t136957 = true := by
  decide +kernel
def t136956 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t136956_ok : checkTreeNode 12 85 12 [1,9,3,0,7,8,0,5,0,4,2] [11] [] t136956 = true := by
  decide +kernel
def t136955 : CertTree := (.advance 0 3 t171682)
theorem t136955_ok : checkTreeNode 12 85 12 [1,8,3,0,7,0,10,5,0,4,2] [] [] t136955 = true := by
  dsimp only [t136955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171682_ok]
  decide +kernel
def t136954 : CertTree := (.advance 0 3 t171681)
theorem t136954_ok : checkTreeNode 12 85 12 [1,8,3,0,7,10,0,5,0,4,2] [] [] t136954 = true := by
  dsimp only [t136954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171681_ok]
  decide +kernel
def t136953 : CertTree := (.conflictDup 5 7 8 11)
theorem t136953_ok : checkTreeNode 12 85 12 [1,0,3,7,0,9,8,5,11,4,2] [] [] t136953 = true := by
  decide +kernel
def t136952 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e25261a3082)] [])
theorem t136952_ok : checkTreeNode 12 85 12 [1,0,3,7,11,9,8,5,0,4,2] [] [] t136952 = true := by
  decide +kernel
def t136951 : CertTree := (.conflictDup 0 4 5 8)
theorem t136951_ok : checkTreeNode 12 85 12 [1,11,3,7,0,9,8,5,0,4,2] [] [] t136951 = true := by
  decide +kernel
def t136950 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t136950_ok : checkTreeNode 12 85 12 [1,0,3,7,0,9,8,5,0,4,2] [11] [] t136950 = true := by
  decide +kernel
def t136949 : CertTree := (.conflictDup 5 7 8 11)
theorem t136949_ok : checkTreeNode 12 85 12 [1,0,3,7,0,8,9,5,11,4,2] [] [] t136949 = true := by
  decide +kernel
def t136948 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e25261a3082)] [])
theorem t136948_ok : checkTreeNode 12 85 12 [1,0,3,7,11,8,9,5,0,4,2] [] [] t136948 = true := by
  decide +kernel
def t136947 : CertTree := (.conflictDup 1 3 6 8)
theorem t136947_ok : checkTreeNode 12 85 12 [1,11,3,7,0,8,9,5,0,4,2] [] [] t136947 = true := by
  decide +kernel
def t136946 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t136946_ok : checkTreeNode 12 85 12 [1,0,3,7,0,8,9,5,0,4,2] [11] [] t136946 = true := by
  decide +kernel
def t98490 : CertTree := (.conflictDup 5 7 7 9)
theorem t98490_ok : checkTreeNode 12 85 11 [1,0,3,0,9,8,7,5,10,4,2] [] [] t98490 = true := by
  decide +kernel
def t98489 : CertTree := (.dual 10002 [(909,p 0x2e5a502d27162882),(455,p 0x172528122082)] [])
theorem t98489_ok : checkTreeNode 12 85 11 [1,0,3,10,9,8,7,5,0,4,2] [] [] t98489 = true := by
  decide +kernel
def t98488 : CertTree := (.advance 0 2 t136967)
theorem t98488_ok : checkTreeNode 12 85 11 [1,10,3,0,9,8,7,5,0,4,2] [] [] t98488 = true := by
  dsimp only [t98488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136967_ok]
  decide +kernel
def t98487 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98487_ok : checkTreeNode 12 85 11 [1,0,3,0,9,8,7,5,0,4,2] [10] [] t98487 = true := by
  decide +kernel
def t98486 : CertTree := (.conflictDup 5 7 8 11)
theorem t98486_ok : checkTreeNode 12 85 11 [1,0,3,0,8,9,7,5,10,4,2] [] [] t98486 = true := by
  decide +kernel
def t98485 : CertTree := (.conflictDup 2 5 5 8)
theorem t98485_ok : checkTreeNode 12 85 11 [1,0,3,10,8,9,7,5,0,4,2] [] [] t98485 = true := by
  decide +kernel
def t98484 : CertTree := (.advance 0 2 t136966)
theorem t98484_ok : checkTreeNode 12 85 11 [1,10,3,0,8,9,7,5,0,4,2] [] [] t98484 = true := by
  dsimp only [t98484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136966_ok]
  decide +kernel
def t98483 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98483_ok : checkTreeNode 12 85 11 [1,0,3,0,8,9,7,5,0,4,2] [10] [] t98483 = true := by
  decide +kernel
def t98482 : CertTree := (.conflictDup 5 7 8 11)
theorem t98482_ok : checkTreeNode 12 85 11 [1,0,3,8,0,9,7,5,10,4,2] [] [] t98482 = true := by
  decide +kernel
def t98481 : CertTree := (.conflictDup 2 5 5 8)
theorem t98481_ok : checkTreeNode 12 85 11 [1,0,3,8,10,9,7,5,0,4,2] [] [] t98481 = true := by
  decide +kernel
def t98480 : CertTree := (.conflictDup 1 4 5 8)
theorem t98480_ok : checkTreeNode 12 85 11 [1,10,3,8,0,9,7,5,0,4,2] [] [] t98480 = true := by
  decide +kernel
def t98479 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t98479_ok : checkTreeNode 12 85 11 [1,0,3,8,0,9,7,5,0,4,2] [10] [] t98479 = true := by
  decide +kernel
def t98478 : CertTree := (.conflictDup 4 6 8 11)
theorem t98478_ok : checkTreeNode 12 85 11 [1,0,3,0,9,7,8,5,10,4,2] [] [] t98478 = true := by
  decide +kernel
def t98477 : CertTree := (.conflictDup 2 4 6 8)
theorem t98477_ok : checkTreeNode 12 85 11 [1,0,3,10,9,7,8,5,0,4,2] [] [] t98477 = true := by
  decide +kernel
def t98476 : CertTree := (.conflictDup 1 3 6 8)
theorem t98476_ok : checkTreeNode 12 85 11 [1,10,3,0,9,7,8,5,0,4,2] [] [] t98476 = true := by
  decide +kernel
def t98475 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98475_ok : checkTreeNode 12 85 11 [1,0,3,0,9,7,8,5,0,4,2] [10] [] t98475 = true := by
  decide +kernel
def t98474 : CertTree := (.conflictDup 5 7 7 9)
theorem t98474_ok : checkTreeNode 12 85 11 [1,0,3,9,0,7,8,5,10,4,2] [] [] t98474 = true := by
  decide +kernel
def t98473 : CertTree := (.dual 10002 [(909,p 0x2e5a502d27162882),(455,p 0x172528122082)] [])
theorem t98473_ok : checkTreeNode 12 85 11 [1,0,3,9,10,7,8,5,0,4,2] [] [] t98473 = true := by
  decide +kernel
def t98472 : CertTree := (.conflictDup 1 3 6 8)
theorem t98472_ok : checkTreeNode 12 85 11 [1,10,3,9,0,7,8,5,0,4,2] [] [] t98472 = true := by
  decide +kernel
def t98471 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t98471_ok : checkTreeNode 12 85 11 [1,0,3,9,0,7,8,5,0,4,2] [10] [] t98471 = true := by
  decide +kernel
def t98470 : CertTree := (.conflictDup 5 7 8 11)
theorem t98470_ok : checkTreeNode 12 85 11 [1,0,3,0,8,7,9,5,10,4,2] [] [] t98470 = true := by
  decide +kernel
def t98469 : CertTree := (.conflictDup 2 5 5 8)
theorem t98469_ok : checkTreeNode 12 85 11 [1,0,3,10,8,7,9,5,0,4,2] [] [] t98469 = true := by
  decide +kernel
def t98468 : CertTree := (.conflictDup 0 3 6 8)
theorem t98468_ok : checkTreeNode 12 85 11 [1,10,3,0,8,7,9,5,0,4,2] [] [] t98468 = true := by
  decide +kernel
def t98467 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98467_ok : checkTreeNode 12 85 11 [1,0,3,0,8,7,9,5,0,4,2] [10] [] t98467 = true := by
  decide +kernel
def t98466 : CertTree := (.branch false t136962 [(3,t136963),(6,t136964),(8,t136965)])
theorem t98466_ok : checkTreeNode 12 85 11 [1,9,3,0,8,7,0,5,0,4,2] [] [] t98466 = true := by
  dsimp only [t98466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136962_ok,t136963_ok,t136964_ok,t136965_ok]
  decide +kernel
def t98465 : CertTree := (.conflictDup 5 7 8 11)
theorem t98465_ok : checkTreeNode 12 85 11 [1,0,3,8,0,7,9,5,10,4,2] [] [] t98465 = true := by
  decide +kernel
def t98464 : CertTree := (.conflictDup 2 5 5 8)
theorem t98464_ok : checkTreeNode 12 85 11 [1,0,3,8,10,7,9,5,0,4,2] [] [] t98464 = true := by
  decide +kernel
def t98463 : CertTree := (.conflictDup 0 3 6 8)
theorem t98463_ok : checkTreeNode 12 85 11 [1,10,3,8,0,7,9,5,0,4,2] [] [] t98463 = true := by
  decide +kernel
def t98462 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t98462_ok : checkTreeNode 12 85 11 [1,0,3,8,0,7,9,5,0,4,2] [10] [] t98462 = true := by
  decide +kernel
def t98461 : CertTree := (.dual 10002 [(1429,p 0x1120e61a58841842082102),(714,p 0x111ce61a2108),(2143,p 0x1ce71a2108)] [])
theorem t98461_ok : checkTreeNode 12 85 11 [1,8,3,0,0,7,0,5,10,4,2] [] [] t98461 = true := by
  decide +kernel
def t98460 : CertTree := (.advance 1 3 t136961)
theorem t98460_ok : checkTreeNode 12 85 11 [1,8,3,0,0,7,10,5,0,4,2] [] [] t98460 = true := by
  dsimp only [t98460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136961_ok]
  decide +kernel
def t98459 : CertTree := (.advance 1 3 t136960)
theorem t98459_ok : checkTreeNode 12 85 11 [1,8,3,0,10,7,0,5,0,4,2] [] [] t98459 = true := by
  dsimp only [t98459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136960_ok]
  decide +kernel
def t98458 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3452902946),(3333,p 0x739c294a)] [])
theorem t98458_ok : checkTreeNode 12 85 11 [1,8,3,10,0,7,0,5,0,4,2] [] [] t98458 = true := by
  decide +kernel
def t98457 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t98457_ok : checkTreeNode 12 85 11 [1,8,3,0,0,7,0,5,0,4,2] [10] [] t98457 = true := by
  decide +kernel
def t98456 : CertTree := (.conflictDup 4 6 8 11)
theorem t98456_ok : checkTreeNode 12 85 11 [1,0,3,0,7,9,8,5,10,4,2] [] [] t98456 = true := by
  decide +kernel
def t98455 : CertTree := (.conflictDup 2 4 6 8)
theorem t98455_ok : checkTreeNode 12 85 11 [1,0,3,10,7,9,8,5,0,4,2] [] [] t98455 = true := by
  decide +kernel
def t98454 : CertTree := (.conflictDup 1 3 6 8)
theorem t98454_ok : checkTreeNode 12 85 11 [1,10,3,0,7,9,8,5,0,4,2] [] [] t98454 = true := by
  decide +kernel
def t98453 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98453_ok : checkTreeNode 12 85 11 [1,0,3,0,7,9,8,5,0,4,2] [10] [] t98453 = true := by
  decide +kernel
def t98452 : CertTree := (.conflictDup 6 8 8 10)
theorem t98452_ok : checkTreeNode 12 85 11 [1,0,3,0,7,8,9,5,10,4,2] [] [] t98452 = true := by
  decide +kernel
def t98451 : CertTree := (.conflictDup 3 5 5 7)
theorem t98451_ok : checkTreeNode 12 85 11 [1,0,3,10,7,8,9,5,0,4,2] [] [] t98451 = true := by
  decide +kernel
def t98450 : CertTree := (.conflictDup 0 3 6 8)
theorem t98450_ok : checkTreeNode 12 85 11 [1,10,3,0,7,8,9,5,0,4,2] [] [] t98450 = true := by
  decide +kernel
def t98449 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98449_ok : checkTreeNode 12 85 11 [1,0,3,0,7,8,9,5,0,4,2] [10] [] t98449 = true := by
  decide +kernel
def t98448 : CertTree := (.branch false t136956 [(3,t136957),(6,t136958),(8,t136959)])
theorem t98448_ok : checkTreeNode 12 85 11 [1,9,3,0,7,8,0,5,0,4,2] [] [] t98448 = true := by
  dsimp only [t98448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136956_ok,t136957_ok,t136958_ok,t136959_ok]
  decide +kernel
def t98447 : CertTree := (.dual 10002 [(1667,p 0x133c731458a41842082102),(1666,p 0x1e318c)] [])
theorem t98447_ok : checkTreeNode 12 85 11 [1,8,3,0,7,0,0,5,10,4,2] [] [] t98447 = true := by
  decide +kernel
def t98446 : CertTree := (.advance 1 3 t136955)
theorem t98446_ok : checkTreeNode 12 85 11 [1,8,3,0,7,0,10,5,0,4,2] [] [] t98446 = true := by
  dsimp only [t98446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136955_ok]
  decide +kernel
def t98445 : CertTree := (.advance 1 3 t136954)
theorem t98445_ok : checkTreeNode 12 85 11 [1,8,3,0,7,10,0,5,0,4,2] [] [] t98445 = true := by
  dsimp only [t98445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136954_ok]
  decide +kernel
def t98444 : CertTree := (.dual 8 [(1,p 0x172d282a89062863103186)] [])
theorem t98444_ok : checkTreeNode 12 85 11 [1,8,3,10,7,0,0,5,0,4,2] [] [] t98444 = true := by
  decide +kernel
def t98443 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t98443_ok : checkTreeNode 12 85 11 [1,8,3,0,7,0,0,5,0,4,2] [10] [] t98443 = true := by
  decide +kernel
def t98442 : CertTree := (.branch false t136950 [(1,t136951),(4,t136952),(8,t136953)])
theorem t98442_ok : checkTreeNode 12 85 11 [1,0,3,7,0,9,8,5,0,4,2] [] [] t98442 = true := by
  dsimp only [t98442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136950_ok,t136951_ok,t136952_ok,t136953_ok]
  decide +kernel
def t98441 : CertTree := (.branch false t136946 [(1,t136947),(4,t136948),(8,t136949)])
theorem t98441_ok : checkTreeNode 12 85 11 [1,0,3,7,0,8,9,5,0,4,2] [] [] t98441 = true := by
  dsimp only [t98441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136946_ok,t136947_ok,t136948_ok,t136949_ok]
  decide +kernel
def t60665 : CertTree := (.conflictDup 5 7 8 11)
theorem t60665_ok : checkTreeNode 12 85 10 [1,0,3,0,0,8,7,5,9,4,2] [] [] t60665 = true := by
  decide +kernel
def t60664 : CertTree := (.branch false t98487 [(1,t98488),(3,t98489),(8,t98490)])
theorem t60664_ok : checkTreeNode 12 85 10 [1,0,3,0,9,8,7,5,0,4,2] [] [] t60664 = true := by
  dsimp only [t60664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98487_ok,t98488_ok,t98489_ok,t98490_ok]
  decide +kernel
def t60663 : CertTree := (.conflictDup 2 4 6 8)
theorem t60663_ok : checkTreeNode 12 85 10 [1,0,3,9,0,8,7,5,0,4,2] [] [] t60663 = true := by
  decide +kernel
def t60662 : CertTree := (.conflictDup 1 3 6 8)
theorem t60662_ok : checkTreeNode 12 85 10 [1,9,3,0,0,8,7,5,0,4,2] [] [] t60662 = true := by
  decide +kernel
def t60661 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t60661_ok : checkTreeNode 12 85 10 [1,0,3,0,0,8,7,5,0,4,2] [9] [] t60661 = true := by
  decide +kernel
def t60660 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t60660_ok : checkTreeNode 12 85 10 [1,0,3,0,8,0,7,5,9,4,2] [] [] t60660 = true := by
  decide +kernel
def t60659 : CertTree := (.branch false t98483 [(1,t98484),(3,t98485),(8,t98486)])
theorem t60659_ok : checkTreeNode 12 85 10 [1,0,3,0,8,9,7,5,0,4,2] [] [] t60659 = true := by
  dsimp only [t60659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98483_ok,t98484_ok,t98485_ok,t98486_ok]
  decide +kernel
def t60658 : CertTree := (.conflictDup 2 4 6 8)
theorem t60658_ok : checkTreeNode 12 85 10 [1,0,3,9,8,0,7,5,0,4,2] [] [] t60658 = true := by
  decide +kernel
def t60657 : CertTree := (.conflictDup 1 3 6 8)
theorem t60657_ok : checkTreeNode 12 85 10 [1,9,3,0,8,0,7,5,0,4,2] [] [] t60657 = true := by
  decide +kernel
def t60656 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t60656_ok : checkTreeNode 12 85 10 [1,0,3,0,8,0,7,5,0,4,2] [9] [] t60656 = true := by
  decide +kernel
def t60655 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t60655_ok : checkTreeNode 12 85 10 [1,0,3,8,0,0,7,5,9,4,2] [] [] t60655 = true := by
  decide +kernel
def t60654 : CertTree := (.branch false t98479 [(1,t98480),(4,t98481),(8,t98482)])
theorem t60654_ok : checkTreeNode 12 85 10 [1,0,3,8,0,9,7,5,0,4,2] [] [] t60654 = true := by
  dsimp only [t60654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98479_ok,t98480_ok,t98481_ok,t98482_ok]
  decide +kernel
def t60653 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t60653_ok : checkTreeNode 12 85 10 [1,0,3,8,9,0,7,5,0,4,2] [] [] t60653 = true := by
  decide +kernel
def t60652 : CertTree := (.conflictDup 1 3 6 8)
theorem t60652_ok : checkTreeNode 12 85 10 [1,9,3,8,0,0,7,5,0,4,2] [] [] t60652 = true := by
  decide +kernel
def t60651 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t60651_ok : checkTreeNode 12 85 10 [1,0,3,8,0,0,7,5,0,4,2] [9] [] t60651 = true := by
  decide +kernel
def t60650 : CertTree := (.conflictDup 5 7 8 11)
theorem t60650_ok : checkTreeNode 12 85 10 [1,0,3,0,0,7,8,5,9,4,2] [] [] t60650 = true := by
  decide +kernel
def t60649 : CertTree := (.branch false t98475 [(1,t98476),(3,t98477),(8,t98478)])
theorem t60649_ok : checkTreeNode 12 85 10 [1,0,3,0,9,7,8,5,0,4,2] [] [] t60649 = true := by
  dsimp only [t60649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98475_ok,t98476_ok,t98477_ok,t98478_ok]
  decide +kernel
def t60648 : CertTree := (.branch false t98471 [(1,t98472),(4,t98473),(8,t98474)])
theorem t60648_ok : checkTreeNode 12 85 10 [1,0,3,9,0,7,8,5,0,4,2] [] [] t60648 = true := by
  dsimp only [t60648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98471_ok,t98472_ok,t98473_ok,t98474_ok]
  decide +kernel
def t60647 : CertTree := (.conflictDup 0 3 6 8)
theorem t60647_ok : checkTreeNode 12 85 10 [1,9,3,0,0,7,8,5,0,4,2] [] [] t60647 = true := by
  decide +kernel
def t60646 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t60646_ok : checkTreeNode 12 85 10 [1,0,3,0,0,7,8,5,0,4,2] [9] [] t60646 = true := by
  decide +kernel
def t60645 : CertTree := (.conflictDup 4 6 8 11)
theorem t60645_ok : checkTreeNode 12 85 10 [1,0,3,0,8,7,0,5,9,4,2] [] [] t60645 = true := by
  decide +kernel
def t60644 : CertTree := (.branch false t98467 [(1,t98468),(3,t98469),(8,t98470)])
theorem t60644_ok : checkTreeNode 12 85 10 [1,0,3,0,8,7,9,5,0,4,2] [] [] t60644 = true := by
  dsimp only [t60644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98467_ok,t98468_ok,t98469_ok,t98470_ok]
  decide +kernel
def t60643 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t60643_ok : checkTreeNode 12 85 10 [1,0,3,9,8,7,0,5,0,4,2] [] [] t60643 = true := by
  decide +kernel
def t60642 : CertTree := (.advance 0 2 t98466)
theorem t60642_ok : checkTreeNode 12 85 10 [1,9,3,0,8,7,0,5,0,4,2] [] [] t60642 = true := by
  dsimp only [t60642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98466_ok]
  decide +kernel
def t60641 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t60641_ok : checkTreeNode 12 85 10 [1,0,3,0,8,7,0,5,0,4,2] [9] [] t60641 = true := by
  decide +kernel
def t60640 : CertTree := (.dual 10001 [(196,p 0x1724e622394818a3162882),(196,p 0x1320e622314814a3122082),(784,p 0x1320e61e314814a3122082),(197,p 0x1120e61e294814a3121882),(392,p 0x41ce18a50e1882)] [])
theorem t60640_ok : checkTreeNode 12 85 10 [1,0,3,8,0,7,0,5,9,4,2] [] [] t60640 = true := by
  decide +kernel
def t60639 : CertTree := (.branch false t98462 [(1,t98463),(4,t98464),(8,t98465)])
theorem t60639_ok : checkTreeNode 12 85 10 [1,0,3,8,0,7,9,5,0,4,2] [] [] t60639 = true := by
  dsimp only [t60639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98462_ok,t98463_ok,t98464_ok,t98465_ok]
  decide +kernel
def t60638 : CertTree := (.dual 10001 [(278,p 0x2e5a505c939841ca1ce4162882),(555,p 0x172d282641cc1ce5162882),(556,p 0x172d282241cc1ce5122082)] [])
theorem t60638_ok : checkTreeNode 12 85 10 [1,0,3,8,9,7,0,5,0,4,2] [] [] t60638 = true := by
  decide +kernel
def t60637 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946),(1,p 0x39ce)] [])
theorem t60637_ok : checkTreeNode 12 85 10 [1,9,3,8,0,7,0,5,0,4,2] [] [] t60637 = true := by
  decide +kernel
def t60636 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t60636_ok : checkTreeNode 12 85 10 [1,0,3,8,0,7,0,5,0,4,2] [9] [] t60636 = true := by
  decide +kernel
def t60635 : CertTree := (.branch false t98457 [(3,t98458),(4,t98459),(6,t98460),(8,t98461)])
theorem t60635_ok : checkTreeNode 12 85 10 [1,8,3,0,0,7,0,5,0,4,2] [] [] t60635 = true := by
  dsimp only [t60635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98457_ok,t98458_ok,t98459_ok,t98460_ok,t98461_ok]
  decide +kernel
def t60634 : CertTree := (.conflictDup 6 8 8 10)
theorem t60634_ok : checkTreeNode 12 85 10 [1,0,3,0,7,0,8,5,9,4,2] [] [] t60634 = true := by
  decide +kernel
def t60633 : CertTree := (.branch false t98453 [(1,t98454),(3,t98455),(8,t98456)])
theorem t60633_ok : checkTreeNode 12 85 10 [1,0,3,0,7,9,8,5,0,4,2] [] [] t60633 = true := by
  dsimp only [t60633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98453_ok,t98454_ok,t98455_ok,t98456_ok]
  decide +kernel
def t60632 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t60632_ok : checkTreeNode 12 85 10 [1,0,3,9,7,0,8,5,0,4,2] [] [] t60632 = true := by
  decide +kernel
def t60631 : CertTree := (.conflictDup 0 3 6 8)
theorem t60631_ok : checkTreeNode 12 85 10 [1,9,3,0,7,0,8,5,0,4,2] [] [] t60631 = true := by
  decide +kernel
def t60630 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t60630_ok : checkTreeNode 12 85 10 [1,0,3,0,7,0,8,5,0,4,2] [9] [] t60630 = true := by
  decide +kernel
def t60629 : CertTree := (.conflictDup 4 6 8 11)
theorem t60629_ok : checkTreeNode 12 85 10 [1,0,3,0,7,8,0,5,9,4,2] [] [] t60629 = true := by
  decide +kernel
def t60628 : CertTree := (.branch false t98449 [(1,t98450),(3,t98451),(8,t98452)])
theorem t60628_ok : checkTreeNode 12 85 10 [1,0,3,0,7,8,9,5,0,4,2] [] [] t60628 = true := by
  dsimp only [t60628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98449_ok,t98450_ok,t98451_ok,t98452_ok]
  decide +kernel
def t60627 : CertTree := (.dual 10001 [(278,p 0x2e5a505c939841ca1ce4162882),(555,p 0x172d282641cc1ce5162882),(556,p 0x172d282241cc1ce5122082)] [])
theorem t60627_ok : checkTreeNode 12 85 10 [1,0,3,9,7,8,0,5,0,4,2] [] [] t60627 = true := by
  decide +kernel
def t60626 : CertTree := (.advance 0 2 t98448)
theorem t60626_ok : checkTreeNode 12 85 10 [1,9,3,0,7,8,0,5,0,4,2] [] [] t60626 = true := by
  dsimp only [t60626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98448_ok]
  decide +kernel
def t60625 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t60625_ok : checkTreeNode 12 85 10 [1,0,3,0,7,8,0,5,0,4,2] [9] [] t60625 = true := by
  decide +kernel
def t60624 : CertTree := (.branch false t98443 [(3,t98444),(5,t98445),(6,t98446),(8,t98447)])
theorem t60624_ok : checkTreeNode 12 85 10 [1,8,3,0,7,0,0,5,0,4,2] [] [] t60624 = true := by
  dsimp only [t60624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98443_ok,t98444_ok,t98445_ok,t98446_ok,t98447_ok]
  decide +kernel
def t60623 : CertTree := (.conflictDup 6 8 8 10)
theorem t60623_ok : checkTreeNode 12 85 10 [1,0,3,7,0,0,8,5,9,4,2] [] [] t60623 = true := by
  decide +kernel
def t60622 : CertTree := (.advance 2 4 t98442)
theorem t60622_ok : checkTreeNode 12 85 10 [1,0,3,7,0,9,8,5,0,4,2] [] [] t60622 = true := by
  dsimp only [t60622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98442_ok]
  decide +kernel
def t60621 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t60621_ok : checkTreeNode 12 85 10 [1,0,3,7,9,0,8,5,0,4,2] [] [] t60621 = true := by
  decide +kernel
def t60620 : CertTree := (.conflictDup 0 3 6 8)
theorem t60620_ok : checkTreeNode 12 85 10 [1,9,3,7,0,0,8,5,0,4,2] [] [] t60620 = true := by
  decide +kernel
def t60619 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t60619_ok : checkTreeNode 12 85 10 [1,0,3,7,0,0,8,5,0,4,2] [9] [] t60619 = true := by
  decide +kernel
def t60618 : CertTree := (.dual 10002 [(556,p 0x1320e61e314818a3122082),(277,p 0x1320e61e314814a3122082),(556,p 0x1120e61e314814a3122082),(278,p 0x111ce61a294814a3122082)] [])
theorem t60618_ok : checkTreeNode 12 85 10 [1,0,3,7,0,8,0,5,9,4,2] [] [] t60618 = true := by
  decide +kernel
def t60617 : CertTree := (.advance 2 4 t98441)
theorem t60617_ok : checkTreeNode 12 85 10 [1,0,3,7,0,8,9,5,0,4,2] [] [] t60617 = true := by
  dsimp only [t60617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98441_ok]
  decide +kernel
def t60616 : CertTree := (.dual 10001 [(278,p 0x2e5a505c939841ca1ce4162882),(555,p 0x172d282641cc1ce5162882),(556,p 0x172d282241cc1ce5122082)] [])
theorem t60616_ok : checkTreeNode 12 85 10 [1,0,3,7,9,8,0,5,0,4,2] [] [] t60616 = true := by
  decide +kernel
def t60615 : CertTree := (.conflictDup 0 2 2 4)
theorem t60615_ok : checkTreeNode 12 85 10 [1,9,3,7,0,8,0,5,0,4,2] [] [] t60615 = true := by
  decide +kernel
def t60614 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t60614_ok : checkTreeNode 12 85 10 [1,0,3,7,0,8,0,5,0,4,2] [9] [] t60614 = true := by
  decide +kernel
def t32193 : CertTree := (.conflictDup 6 8 8 10)
theorem t32193_ok : checkTreeNode 12 85 9 [1,0,3,0,0,0,7,5,8,4,2] [] [] t32193 = true := by
  decide +kernel
def t32192 : CertTree := (.branch false t60661 [(1,t60662),(3,t60663),(4,t60664),(8,t60665)])
theorem t32192_ok : checkTreeNode 12 85 9 [1,0,3,0,0,8,7,5,0,4,2] [] [] t32192 = true := by
  dsimp only [t32192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60661_ok,t60662_ok,t60663_ok,t60664_ok,t60665_ok]
  decide +kernel
def t32191 : CertTree := (.branch false t60656 [(1,t60657),(3,t60658),(5,t60659),(8,t60660)])
theorem t32191_ok : checkTreeNode 12 85 9 [1,0,3,0,8,0,7,5,0,4,2] [] [] t32191 = true := by
  dsimp only [t32191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60656_ok,t60657_ok,t60658_ok,t60659_ok,t60660_ok]
  decide +kernel
def t32190 : CertTree := (.branch false t60651 [(1,t60652),(4,t60653),(5,t60654),(8,t60655)])
theorem t32190_ok : checkTreeNode 12 85 9 [1,0,3,8,0,0,7,5,0,4,2] [] [] t32190 = true := by
  dsimp only [t32190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60651_ok,t60652_ok,t60653_ok,t60654_ok,t60655_ok]
  decide +kernel
def t32189 : CertTree := (.conflictDup 0 3 6 8)
theorem t32189_ok : checkTreeNode 12 85 9 [1,8,3,0,0,0,7,5,0,4,2] [] [] t32189 = true := by
  decide +kernel
def t32188 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t32188_ok : checkTreeNode 12 85 9 [1,0,3,0,0,0,7,5,0,4,2] [8] [] t32188 = true := by
  decide +kernel
def t32187 : CertTree := (.dual 10000 [(143,p 0x2e59cc44d1883122082),(571,p 0x2a41cc3cd1883122082),(1429,p 0x2239cc34b10830e1882)] [])
theorem t32187_ok : checkTreeNode 12 85 9 [1,0,3,0,0,7,0,5,8,4,2] [] [] t32187 = true := by
  decide +kernel
def t32186 : CertTree := (.branch false t60646 [(1,t60647),(3,t60648),(4,t60649),(8,t60650)])
theorem t32186_ok : checkTreeNode 12 85 9 [1,0,3,0,0,7,8,5,0,4,2] [] [] t32186 = true := by
  dsimp only [t32186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60646_ok,t60647_ok,t60648_ok,t60649_ok,t60650_ok]
  decide +kernel
def t32185 : CertTree := (.branch false t60641 [(1,t60642),(3,t60643),(6,t60644),(8,t60645)])
theorem t32185_ok : checkTreeNode 12 85 9 [1,0,3,0,8,7,0,5,0,4,2] [] [] t32185 = true := by
  dsimp only [t32185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60641_ok,t60642_ok,t60643_ok,t60644_ok,t60645_ok]
  decide +kernel
def t32184 : CertTree := (.branch false t60636 [(1,t60637),(4,t60638),(6,t60639),(8,t60640)])
theorem t32184_ok : checkTreeNode 12 85 9 [1,0,3,8,0,7,0,5,0,4,2] [] [] t32184 = true := by
  dsimp only [t32184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60636_ok,t60637_ok,t60638_ok,t60639_ok,t60640_ok]
  decide +kernel
def t32183 : CertTree := (.advance 0 2 t60635)
theorem t32183_ok : checkTreeNode 12 85 9 [1,8,3,0,0,7,0,5,0,4,2] [] [] t32183 = true := by
  dsimp only [t32183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60635_ok]
  decide +kernel
def t32182 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t32182_ok : checkTreeNode 12 85 9 [1,0,3,0,0,7,0,5,0,4,2] [8] [] t32182 = true := by
  decide +kernel
def t32181 : CertTree := (.dual 4 [(1,p 0x2278e628b14830e1882)] [])
theorem t32181_ok : checkTreeNode 12 85 9 [1,0,3,0,7,0,0,5,8,4,2] [] [] t32181 = true := by
  decide +kernel
def t32180 : CertTree := (.branch false t60630 [(1,t60631),(3,t60632),(5,t60633),(8,t60634)])
theorem t32180_ok : checkTreeNode 12 85 9 [1,0,3,0,7,0,8,5,0,4,2] [] [] t32180 = true := by
  dsimp only [t32180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60630_ok,t60631_ok,t60632_ok,t60633_ok,t60634_ok]
  decide +kernel
def t32179 : CertTree := (.branch false t60625 [(1,t60626),(3,t60627),(6,t60628),(8,t60629)])
theorem t32179_ok : checkTreeNode 12 85 9 [1,0,3,0,7,8,0,5,0,4,2] [] [] t32179 = true := by
  dsimp only [t32179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60625_ok,t60626_ok,t60627_ok,t60628_ok,t60629_ok]
  decide +kernel
def t32178 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t32178_ok : checkTreeNode 12 85 9 [1,0,3,8,7,0,0,5,0,4,2] [] [] t32178 = true := by
  decide +kernel
def t32177 : CertTree := (.advance 0 2 t60624)
theorem t32177_ok : checkTreeNode 12 85 9 [1,8,3,0,7,0,0,5,0,4,2] [] [] t32177 = true := by
  dsimp only [t32177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60624_ok]
  decide +kernel
def t32176 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t32176_ok : checkTreeNode 12 85 9 [1,0,3,0,7,0,0,5,0,4,2] [8] [] t32176 = true := by
  decide +kernel
def t32175 : CertTree := (.dual 48 [(2,p 0x2e9a2394818a3162882),(1,p 0x2689e314814a3122082),(2,p 0x1144f18a4122082),(3,p 0x113cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t32175_ok : checkTreeNode 12 85 9 [1,0,3,7,0,0,0,5,8,4,2] [] [] t32175 = true := by
  decide +kernel
def t32174 : CertTree := (.branch false t60619 [(1,t60620),(4,t60621),(5,t60622),(8,t60623)])
theorem t32174_ok : checkTreeNode 12 85 9 [1,0,3,7,0,0,8,5,0,4,2] [] [] t32174 = true := by
  dsimp only [t32174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60619_ok,t60620_ok,t60621_ok,t60622_ok,t60623_ok]
  decide +kernel
def t32173 : CertTree := (.branch false t60614 [(1,t60615),(4,t60616),(6,t60617),(8,t60618)])
theorem t32173_ok : checkTreeNode 12 85 9 [1,0,3,7,0,8,0,5,0,4,2] [] [] t32173 = true := by
  dsimp only [t32173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60614_ok,t60615_ok,t60616_ok,t60617_ok,t60618_ok]
  decide +kernel
def t32172 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t32172_ok : checkTreeNode 12 85 9 [1,0,3,7,8,0,0,5,0,4,2] [] [] t32172 = true := by
  decide +kernel
def t32171 : CertTree := (.dual 10002 [(1667,p 0x2e5a504513462902946),(1666,p 0x89a294a)] [])
theorem t32171_ok : checkTreeNode 12 85 9 [1,8,3,7,0,0,0,5,0,4,2] [] [] t32171 = true := by
  decide +kernel
def t32170 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t32170_ok : checkTreeNode 12 85 9 [1,0,3,7,0,0,0,5,0,4,2] [8] [] t32170 = true := by
  decide +kernel
def t16137 : CertTree := (.dual 10000 [(111,p 0x5d744d1883122082),(1111,p 0x4d13cd1483122082),(667,p 0x113cd14840e1882),(111,p 0x1a294a)] [])
theorem t16137_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,0,5,7,4,2] [] [] t16137 = true := by
  decide +kernel
def t16136 : CertTree := (.branch false t32188 [(1,t32189),(3,t32190),(4,t32191),(5,t32192),(8,t32193)])
theorem t16136_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,7,5,0,4,2] [] [] t16136 = true := by
  dsimp only [t16136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32188_ok,t32189_ok,t32190_ok,t32191_ok,t32192_ok,t32193_ok]
  decide +kernel
def t16135 : CertTree := (.branch false t32182 [(1,t32183),(3,t32184),(4,t32185),(6,t32186),(8,t32187)])
theorem t16135_ok : checkTreeNode 12 85 8 [1,0,3,0,0,7,0,5,0,4,2] [] [] t16135 = true := by
  dsimp only [t16135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32182_ok,t32183_ok,t32184_ok,t32185_ok,t32186_ok,t32187_ok]
  decide +kernel
def t16134 : CertTree := (.branch false t32176 [(1,t32177),(3,t32178),(5,t32179),(6,t32180),(8,t32181)])
theorem t16134_ok : checkTreeNode 12 85 8 [1,0,3,0,7,0,0,5,0,4,2] [] [] t16134 = true := by
  dsimp only [t16134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32176_ok,t32177_ok,t32178_ok,t32179_ok,t32180_ok,t32181_ok]
  decide +kernel
def t16133 : CertTree := (.branch false t32170 [(1,t32171),(4,t32172),(5,t32173),(6,t32174),(8,t32175)])
theorem t16133_ok : checkTreeNode 12 85 8 [1,0,3,7,0,0,0,5,0,4,2] [] [] t16133 = true := by
  dsimp only [t16133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32170_ok,t32171_ok,t32172_ok,t32173_ok,t32174_ok,t32175_ok]
  decide +kernel
def t16132 : CertTree := (.dual 8 [(1,p 0x172d282289a58a41842082102),(2,p 0x25291e6962108),(2,p 0x79a294a)] [])
theorem t16132_ok : checkTreeNode 12 85 8 [1,7,3,0,0,0,0,5,0,4,2] [] [] t16132 = true := by
  decide +kernel
def t16131 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t16131_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,0,5,0,4,2] [7] [] t16131 = true := by
  decide +kernel
def t7437 : CertTree := (.branch false t16131 [(1,t16132),(3,t16133),(4,t16134),(5,t16135),(6,t16136),(8,t16137)])
theorem t7437_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,0,5,0,4,2] [] [] t7437 = true := by
  dsimp only [t7437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16131_ok,t16132_ok,t16133_ok,t16134_ok,t16135_ok,t16136_ok,t16137_ok]
  decide +kernel
def t2894 : CertTree := (.advance 9 11 t7437)
theorem t2894_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,0,5,0,4,2] [] [] t2894 = true := by
  dsimp only [t2894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7437_ok]
  decide +kernel
end Pure12L85
