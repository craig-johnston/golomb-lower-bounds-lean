import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229617 : CertTree := (.conflictDup 1 4 7 10)
theorem t229617_ok : checkTreeNode 11 72 17 [7,3,1,16,5,8,9,6,12,2] [] [] t229617 = true := by
  decide +kernel
def t229616 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229616_ok : checkTreeNode 11 72 17 [7,3,1,0,5,8,9,6,12,2] [16] [] t229616 = true := by
  decide +kernel
def t229615 : CertTree := (.conflictDup 1 5 7 10)
theorem t229615_ok : checkTreeNode 11 72 17 [6,3,1,16,5,8,7,11,12,2] [] [] t229615 = true := by
  decide +kernel
def t229614 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229614_ok : checkTreeNode 11 72 17 [6,3,1,0,5,8,7,11,12,2] [16] [] t229614 = true := by
  decide +kernel
def t228045 : CertTree := (.conflictDup 1 4 7 9)
theorem t228045_ok : checkTreeNode 11 72 16 [6,3,1,15,8,5,11,7,12,2] [] [] t228045 = true := by
  decide +kernel
def t228044 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228044_ok : checkTreeNode 11 72 16 [6,3,1,0,8,5,11,7,12,2] [15] [] t228044 = true := by
  decide +kernel
def t228043 : CertTree := (.branch false t229616 [(3,t229617)])
theorem t228043_ok : checkTreeNode 11 72 16 [7,3,1,0,5,8,9,6,12,2] [] [] t228043 = true := by
  dsimp only [t228043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229616_ok,t229617_ok]
  decide +kernel
def t228042 : CertTree := (.branch false t229614 [(3,t229615)])
theorem t228042_ok : checkTreeNode 11 72 16 [6,3,1,0,5,8,7,11,12,2] [] [] t228042 = true := by
  dsimp only [t228042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229614_ok,t229615_ok]
  decide +kernel
def t224949 : CertTree := (.branch false t228044 [(3,t228045)])
theorem t224949_ok : checkTreeNode 11 72 15 [6,3,1,0,8,5,11,7,12,2] [] [] t224949 = true := by
  dsimp only [t224949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228044_ok,t228045_ok]
  decide +kernel
def t224948 : CertTree := (.advance 6 8 t228043)
theorem t224948_ok : checkTreeNode 11 72 15 [7,3,1,0,5,8,9,6,12,2] [] [] t224948 = true := by
  dsimp only [t224948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228043_ok]
  decide +kernel
def t224947 : CertTree := (.conflictDup 2 5 7 9)
theorem t224947_ok : checkTreeNode 11 72 15 [8,3,1,14,5,10,6,13,7,2] [] [] t224947 = true := by
  decide +kernel
def t224946 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224946_ok : checkTreeNode 11 72 15 [8,3,1,0,5,10,6,13,7,2] [14] [] t224946 = true := by
  decide +kernel
def t224945 : CertTree := (.advance 5 7 t228042)
theorem t224945_ok : checkTreeNode 11 72 15 [6,3,1,0,5,8,7,11,12,2] [] [] t224945 = true := by
  dsimp only [t224945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228042_ok]
  decide +kernel
def t218092 : CertTree := (.advance 8 10 t224949)
theorem t218092_ok : checkTreeNode 11 72 14 [6,3,1,0,8,5,11,7,12,2] [] [] t218092 = true := by
  dsimp only [t218092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224949_ok]
  decide +kernel
def t218091 : CertTree := (.advance 8 10 t224948)
theorem t218091_ok : checkTreeNode 11 72 14 [7,3,1,0,5,8,9,6,12,2] [] [] t218091 = true := by
  dsimp only [t218091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224948_ok]
  decide +kernel
def t218090 : CertTree := (.branch false t224946 [(3,t224947)])
theorem t218090_ok : checkTreeNode 11 72 14 [8,3,1,0,5,10,6,13,7,2] [] [] t218090 = true := by
  dsimp only [t218090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224946_ok,t224947_ok]
  decide +kernel
def t218089 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t218089_ok : checkTreeNode 11 72 14 [8,3,1,13,5,10,6,0,7,2] [] [] t218089 = true := by
  decide +kernel
def t218088 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t218088_ok : checkTreeNode 11 72 14 [8,3,1,0,5,10,6,0,7,2] [13] [] t218088 = true := by
  decide +kernel
def t218087 : CertTree := (.conflictDup 2 4 8 10)
theorem t218087_ok : checkTreeNode 11 72 14 [6,3,1,13,5,11,7,8,12,2] [] [] t218087 = true := by
  decide +kernel
def t218086 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t218086_ok : checkTreeNode 11 72 14 [6,3,1,0,5,11,7,8,12,2] [13] [] t218086 = true := by
  decide +kernel
def t218085 : CertTree := (.advance 8 10 t224945)
theorem t218085_ok : checkTreeNode 11 72 14 [6,3,1,0,5,8,7,11,12,2] [] [] t218085 = true := by
  dsimp only [t218085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224945_ok]
  decide +kernel
def t203748 : CertTree := (.advance 4 6 t218092)
theorem t203748_ok : checkTreeNode 11 72 13 [6,3,1,0,8,5,11,7,12,2] [] [] t203748 = true := by
  dsimp only [t203748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218092_ok]
  decide +kernel
def t203747 : CertTree := (.conflictDup 1 4 5 7)
theorem t203747_ok : checkTreeNode 11 72 13 [6,3,1,12,8,5,11,7,0,2] [] [] t203747 = true := by
  decide +kernel
def t203746 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203746_ok : checkTreeNode 11 72 13 [6,3,1,0,8,5,11,7,0,2] [12] [] t203746 = true := by
  decide +kernel
def t203745 : CertTree := (.advance 4 6 t218091)
theorem t203745_ok : checkTreeNode 11 72 13 [7,3,1,0,5,8,9,6,12,2] [] [] t203745 = true := by
  dsimp only [t203745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218091_ok]
  decide +kernel
def t203744 : CertTree := (.conflictDup 0 4 5 8)
theorem t203744_ok : checkTreeNode 11 72 13 [7,3,1,12,5,8,9,6,0,2] [] [] t203744 = true := by
  decide +kernel
def t203743 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203743_ok : checkTreeNode 11 72 13 [7,3,1,0,5,8,9,6,0,2] [12] [] t203743 = true := by
  decide +kernel
def t203742 : CertTree := (.branch false t218088 [(3,t218089),(7,t218090)])
theorem t203742_ok : checkTreeNode 11 72 13 [8,3,1,0,5,10,6,0,7,2] [] [] t203742 = true := by
  dsimp only [t203742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218088_ok,t218089_ok,t218090_ok]
  decide +kernel
def t203741 : CertTree := (.conflictDup 5 7 7 9)
theorem t203741_ok : checkTreeNode 11 72 13 [6,3,1,0,5,11,8,7,12,2] [] [] t203741 = true := by
  decide +kernel
def t203740 : CertTree := (.conflictDup 1 4 4 6)
theorem t203740_ok : checkTreeNode 11 72 13 [6,3,1,12,5,11,8,7,0,2] [] [] t203740 = true := by
  decide +kernel
def t203739 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203739_ok : checkTreeNode 11 72 13 [6,3,1,0,5,11,8,7,0,2] [12] [] t203739 = true := by
  decide +kernel
def t203738 : CertTree := (.conflictDup 5 7 7 9)
theorem t203738_ok : checkTreeNode 11 72 13 [6,3,1,0,5,8,11,7,12,2] [] [] t203738 = true := by
  decide +kernel
def t203737 : CertTree := (.conflictDup 2 5 6 8)
theorem t203737_ok : checkTreeNode 11 72 13 [6,3,1,12,5,8,11,7,0,2] [] [] t203737 = true := by
  decide +kernel
def t203736 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203736_ok : checkTreeNode 11 72 13 [6,3,1,0,5,8,11,7,0,2] [12] [] t203736 = true := by
  decide +kernel
def t203735 : CertTree := (.branch false t218086 [(3,t218087)])
theorem t203735_ok : checkTreeNode 11 72 13 [6,3,1,0,5,11,7,8,12,2] [] [] t203735 = true := by
  dsimp only [t203735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218086_ok,t218087_ok]
  decide +kernel
def t203734 : CertTree := (.conflictDup 2 5 5 7)
theorem t203734_ok : checkTreeNode 11 72 13 [6,3,1,12,5,11,7,8,0,2] [] [] t203734 = true := by
  decide +kernel
def t203733 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203733_ok : checkTreeNode 11 72 13 [6,3,1,0,5,11,7,8,0,2] [12] [] t203733 = true := by
  decide +kernel
def t203732 : CertTree := (.advance 4 6 t218085)
theorem t203732_ok : checkTreeNode 11 72 13 [6,3,1,0,5,8,7,11,12,2] [] [] t203732 = true := by
  dsimp only [t203732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218085_ok]
  decide +kernel
def t203731 : CertTree := (.conflictDup 2 5 6 8)
theorem t203731_ok : checkTreeNode 11 72 13 [6,3,1,12,5,8,7,11,0,2] [] [] t203731 = true := by
  decide +kernel
def t203730 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203730_ok : checkTreeNode 11 72 13 [6,3,1,0,5,8,7,11,0,2] [12] [] t203730 = true := by
  decide +kernel
def t177846 : CertTree := (.conflictDup 4 6 8 10)
theorem t177846_ok : checkTreeNode 11 72 12 [6,3,1,0,8,5,0,7,11,2] [] [] t177846 = true := by
  decide +kernel
def t177845 : CertTree := (.branch false t203746 [(3,t203747),(8,t203748)])
theorem t177845_ok : checkTreeNode 11 72 12 [6,3,1,0,8,5,11,7,0,2] [] [] t177845 = true := by
  dsimp only [t177845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203746_ok,t203747_ok,t203748_ok]
  decide +kernel
def t177844 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t177844_ok : checkTreeNode 11 72 12 [6,3,1,11,8,5,0,7,0,2] [] [] t177844 = true := by
  decide +kernel
def t177843 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177843_ok : checkTreeNode 11 72 12 [6,3,1,0,8,5,0,7,0,2] [11] [] t177843 = true := by
  decide +kernel
def t177842 : CertTree := (.branch false t203743 [(3,t203744),(8,t203745)])
theorem t177842_ok : checkTreeNode 11 72 12 [7,3,1,0,5,8,9,6,0,2] [] [] t177842 = true := by
  dsimp only [t177842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203743_ok,t203744_ok,t203745_ok]
  decide +kernel
def t177841 : CertTree := (.advance 0 3 t203742)
theorem t177841_ok : checkTreeNode 11 72 12 [8,3,1,0,5,10,6,0,7,2] [] [] t177841 = true := by
  dsimp only [t177841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203742_ok]
  decide +kernel
def t177840 : CertTree := (.dual 7 [(1,p 0x44731458a41852082102)] [])
theorem t177840_ok : checkTreeNode 11 72 12 [6,3,1,0,5,0,8,7,11,2] [] [] t177840 = true := by
  decide +kernel
def t177839 : CertTree := (.branch false t203739 [(3,t203740),(8,t203741)])
theorem t177839_ok : checkTreeNode 11 72 12 [6,3,1,0,5,11,8,7,0,2] [] [] t177839 = true := by
  dsimp only [t177839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203739_ok,t203740_ok,t203741_ok]
  decide +kernel
def t177838 : CertTree := (.conflictDup 1 4 6 8)
theorem t177838_ok : checkTreeNode 11 72 12 [6,3,1,11,5,0,8,7,0,2] [] [] t177838 = true := by
  decide +kernel
def t177837 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177837_ok : checkTreeNode 11 72 12 [6,3,1,0,5,0,8,7,0,2] [11] [] t177837 = true := by
  decide +kernel
def t177836 : CertTree := (.conflictDup 4 6 8 10)
theorem t177836_ok : checkTreeNode 11 72 12 [6,3,1,0,5,8,0,7,11,2] [] [] t177836 = true := by
  decide +kernel
def t177835 : CertTree := (.branch false t203736 [(3,t203737),(8,t203738)])
theorem t177835_ok : checkTreeNode 11 72 12 [6,3,1,0,5,8,11,7,0,2] [] [] t177835 = true := by
  dsimp only [t177835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203736_ok,t203737_ok,t203738_ok]
  decide +kernel
def t177834 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t177834_ok : checkTreeNode 11 72 12 [6,3,1,11,5,8,0,7,0,2] [] [] t177834 = true := by
  decide +kernel
def t177833 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177833_ok : checkTreeNode 11 72 12 [6,3,1,0,5,8,0,7,0,2] [11] [] t177833 = true := by
  decide +kernel
def t177832 : CertTree := (.dual 7 [(1,p 0x44731458a41852082102)] [])
theorem t177832_ok : checkTreeNode 11 72 12 [6,3,1,0,5,0,7,8,11,2] [] [] t177832 = true := by
  decide +kernel
def t177831 : CertTree := (.branch false t203733 [(3,t203734),(8,t203735)])
theorem t177831_ok : checkTreeNode 11 72 12 [6,3,1,0,5,11,7,8,0,2] [] [] t177831 = true := by
  dsimp only [t177831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203733_ok,t203734_ok,t203735_ok]
  decide +kernel
def t177830 : CertTree := (.conflictDup 1 4 6 8)
theorem t177830_ok : checkTreeNode 11 72 12 [6,3,1,11,5,0,7,8,0,2] [] [] t177830 = true := by
  decide +kernel
def t177829 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177829_ok : checkTreeNode 11 72 12 [6,3,1,0,5,0,7,8,0,2] [11] [] t177829 = true := by
  decide +kernel
def t177828 : CertTree := (.conflictDup 4 6 8 10)
theorem t177828_ok : checkTreeNode 11 72 12 [6,3,1,0,5,8,7,0,11,2] [] [] t177828 = true := by
  decide +kernel
def t177827 : CertTree := (.branch false t203730 [(3,t203731),(8,t203732)])
theorem t177827_ok : checkTreeNode 11 72 12 [6,3,1,0,5,8,7,11,0,2] [] [] t177827 = true := by
  dsimp only [t177827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203730_ok,t203731_ok,t203732_ok]
  decide +kernel
def t177826 : CertTree := (.conflictDup 1 4 5 7)
theorem t177826_ok : checkTreeNode 11 72 12 [6,3,1,11,5,8,7,0,0,2] [] [] t177826 = true := by
  decide +kernel
def t177825 : CertTree := (.dual 30 [(1,p 0x555290714830841478c41852082902),(2,p 0x2aa94838841868a41842082102),(2,p 0x54a4202908),(1,p 0xa4a42108)] [])
theorem t177825_ok : checkTreeNode 11 72 12 [6,3,1,0,5,8,7,0,0,2] [11] [] t177825 = true := by
  decide +kernel
def t143719 : CertTree := (.branch false t177843 [(3,t177844),(6,t177845),(8,t177846)])
theorem t143719_ok : checkTreeNode 11 72 11 [6,3,1,0,8,5,0,7,0,2] [] [] t143719 = true := by
  dsimp only [t143719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177843_ok,t177844_ok,t177845_ok,t177846_ok]
  decide +kernel
def t143718 : CertTree := (.advance 0 3 t177842)
theorem t143718_ok : checkTreeNode 11 72 11 [7,3,1,0,5,8,9,6,0,2] [] [] t143718 = true := by
  dsimp only [t143718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177842_ok]
  decide +kernel
def t143717 : CertTree := (.dual 10 [(2,p 0x1e398a2c520c2104),(1,p 0x1a318a)] [])
theorem t143717_ok : checkTreeNode 11 72 11 [8,3,1,0,5,0,6,10,7,2] [] [] t143717 = true := by
  decide +kernel
def t143716 : CertTree := (.advance 0 2 t177841)
theorem t143716_ok : checkTreeNode 11 72 11 [8,3,1,0,5,10,6,0,7,2] [] [] t143716 = true := by
  dsimp only [t143716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177841_ok]
  decide +kernel
def t143715 : CertTree := (.conflictDup 0 2 2 4)
theorem t143715_ok : checkTreeNode 11 72 11 [8,3,1,10,5,0,6,0,7,2] [] [] t143715 = true := by
  decide +kernel
def t143714 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143714_ok : checkTreeNode 11 72 11 [8,3,1,0,5,0,6,0,7,2] [10] [] t143714 = true := by
  decide +kernel
def t143713 : CertTree := (.branch false t177837 [(3,t177838),(5,t177839),(8,t177840)])
theorem t143713_ok : checkTreeNode 11 72 11 [6,3,1,0,5,0,8,7,0,2] [] [] t143713 = true := by
  dsimp only [t143713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177837_ok,t177838_ok,t177839_ok,t177840_ok]
  decide +kernel
def t143712 : CertTree := (.branch false t177833 [(3,t177834),(6,t177835),(8,t177836)])
theorem t143712_ok : checkTreeNode 11 72 11 [6,3,1,0,5,8,0,7,0,2] [] [] t143712 = true := by
  dsimp only [t143712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177833_ok,t177834_ok,t177835_ok,t177836_ok]
  decide +kernel
def t143711 : CertTree := (.branch false t177829 [(3,t177830),(5,t177831),(8,t177832)])
theorem t143711_ok : checkTreeNode 11 72 11 [6,3,1,0,5,0,7,8,0,2] [] [] t143711 = true := by
  dsimp only [t143711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177829_ok,t177830_ok,t177831_ok,t177832_ok]
  decide +kernel
def t143710 : CertTree := (.branch false t177825 [(3,t177826),(7,t177827),(8,t177828)])
theorem t143710_ok : checkTreeNode 11 72 11 [6,3,1,0,5,8,7,0,0,2] [] [] t143710 = true := by
  dsimp only [t143710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177825_ok,t177826_ok,t177827_ok,t177828_ok]
  decide +kernel
def t104308 : CertTree := (.conflictDup 0 3 8 10)
theorem t104308_ok : checkTreeNode 11 72 10 [7,3,1,0,8,5,0,6,9,2] [] [] t104308 = true := by
  decide +kernel
def t104307 : CertTree := (.dual 20 [(1,p 0x15292814938a49868c41862082902),(3,p 0x2a525024420c2104)] [])
theorem t104307_ok : checkTreeNode 11 72 10 [7,3,1,0,8,5,9,6,0,2] [] [] t104307 = true := by
  decide +kernel
def t104306 : CertTree := (.conflictDup 1 4 4 6)
theorem t104306_ok : checkTreeNode 11 72 10 [7,3,1,9,8,5,0,6,0,2] [] [] t104306 = true := by
  decide +kernel
def t104305 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t104305_ok : checkTreeNode 11 72 10 [7,3,1,0,8,5,0,6,0,2] [9] [] t104305 = true := by
  decide +kernel
def t104304 : CertTree := (.advance 0 3 t143719)
theorem t104304_ok : checkTreeNode 11 72 10 [6,3,1,0,8,5,0,7,0,2] [] [] t104304 = true := by
  dsimp only [t104304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143719_ok]
  decide +kernel
def t104303 : CertTree := (.conflictDup 0 3 8 10)
theorem t104303_ok : checkTreeNode 11 72 10 [7,3,1,0,5,8,0,6,9,2] [] [] t104303 = true := by
  decide +kernel
def t104302 : CertTree := (.advance 0 2 t143718)
theorem t104302_ok : checkTreeNode 11 72 10 [7,3,1,0,5,8,9,6,0,2] [] [] t104302 = true := by
  dsimp only [t104302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143718_ok]
  decide +kernel
def t104301 : CertTree := (.conflictDup 1 4 4 6)
theorem t104301_ok : checkTreeNode 11 72 10 [7,3,1,9,5,8,0,6,0,2] [] [] t104301 = true := by
  decide +kernel
def t104300 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t104300_ok : checkTreeNode 11 72 10 [7,3,1,0,5,8,0,6,0,2] [9] [] t104300 = true := by
  decide +kernel
def t104299 : CertTree := (.branch false t143714 [(3,t143715),(5,t143716),(7,t143717)])
theorem t104299_ok : checkTreeNode 11 72 10 [8,3,1,0,5,0,6,0,7,2] [] [] t104299 = true := by
  dsimp only [t104299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143714_ok,t143715_ok,t143716_ok,t143717_ok]
  decide +kernel
def t104298 : CertTree := (.conflictDup 0 3 8 10)
theorem t104298_ok : checkTreeNode 11 72 10 [7,3,1,0,5,8,6,0,9,2] [] [] t104298 = true := by
  decide +kernel
def t104297 : CertTree := (.dual 10000 [(909,p 0xa94940a49c68c41862082902),(2273,p 0x5252)] [])
theorem t104297_ok : checkTreeNode 11 72 10 [7,3,1,0,5,8,6,9,0,2] [] [] t104297 = true := by
  decide +kernel
def t104296 : CertTree := (.conflictDup 3 5 5 7)
theorem t104296_ok : checkTreeNode 11 72 10 [7,3,1,9,5,8,6,0,0,2] [] [] t104296 = true := by
  decide +kernel
def t104295 : CertTree := (.dual 30 [(1,p 0x555290714830841478c41852082902),(2,p 0x2aa94838841868a41842082102),(2,p 0x54a4202908),(1,p 0xa4a42108)] [])
theorem t104295_ok : checkTreeNode 11 72 10 [7,3,1,0,5,8,6,0,0,2] [9] [] t104295 = true := by
  decide +kernel
def t104294 : CertTree := (.advance 0 3 t143713)
theorem t104294_ok : checkTreeNode 11 72 10 [6,3,1,0,5,0,8,7,0,2] [] [] t104294 = true := by
  dsimp only [t104294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143713_ok]
  decide +kernel
def t104293 : CertTree := (.advance 0 3 t143712)
theorem t104293_ok : checkTreeNode 11 72 10 [6,3,1,0,5,8,0,7,0,2] [] [] t104293 = true := by
  dsimp only [t104293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143712_ok]
  decide +kernel
def t104292 : CertTree := (.advance 0 3 t143711)
theorem t104292_ok : checkTreeNode 11 72 10 [6,3,1,0,5,0,7,8,0,2] [] [] t104292 = true := by
  dsimp only [t104292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143711_ok]
  decide +kernel
def t104291 : CertTree := (.advance 0 3 t143710)
theorem t104291_ok : checkTreeNode 11 72 10 [6,3,1,0,5,8,7,0,0,2] [] [] t104291 = true := by
  dsimp only [t104291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143710_ok]
  decide +kernel
def t65321 : CertTree := (.conflictDup 0 2 8 10)
theorem t65321_ok : checkTreeNode 11 72 9 [7,3,1,0,0,5,0,6,8,2] [] [] t65321 = true := by
  decide +kernel
def t65320 : CertTree := (.dual 4 [(1,p 0x14948d24420c2104),(1,p 0x29291a2108)] [])
theorem t65320_ok : checkTreeNode 11 72 9 [7,3,1,0,0,5,8,6,0,2] [] [] t65320 = true := by
  decide +kernel
def t65319 : CertTree := (.branch false t104305 [(3,t104306),(6,t104307),(8,t104308)])
theorem t65319_ok : checkTreeNode 11 72 9 [7,3,1,0,8,5,0,6,0,2] [] [] t65319 = true := by
  dsimp only [t65319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104305_ok,t104306_ok,t104307_ok,t104308_ok]
  decide +kernel
def t65318 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t65318_ok : checkTreeNode 11 72 9 [7,3,1,8,0,5,0,6,0,2] [] [] t65318 = true := by
  decide +kernel
def t65317 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t65317_ok : checkTreeNode 11 72 9 [7,3,1,0,0,5,0,6,0,2] [8] [] t65317 = true := by
  decide +kernel
def t65316 : CertTree := (.conflictDup 0 3 8 10)
theorem t65316_ok : checkTreeNode 11 72 9 [6,3,1,0,0,5,0,7,8,2] [] [] t65316 = true := by
  decide +kernel
def t65315 : CertTree := (.dual 4 [(1,p 0x14948d24420c2104),(1,p 0x29291a2108)] [])
theorem t65315_ok : checkTreeNode 11 72 9 [6,3,1,0,0,5,8,7,0,2] [] [] t65315 = true := by
  decide +kernel
def t65314 : CertTree := (.advance 0 2 t104304)
theorem t65314_ok : checkTreeNode 11 72 9 [6,3,1,0,8,5,0,7,0,2] [] [] t65314 = true := by
  dsimp only [t65314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104304_ok]
  decide +kernel
def t65313 : CertTree := (.conflictDup 0 2 2 4)
theorem t65313_ok : checkTreeNode 11 72 9 [6,3,1,8,0,5,0,7,0,2] [] [] t65313 = true := by
  decide +kernel
def t65312 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t65312_ok : checkTreeNode 11 72 9 [6,3,1,0,0,5,0,7,0,2] [8] [] t65312 = true := by
  decide +kernel
def t65311 : CertTree := (.dual 9 [(2,p 0x88e730b1083084107),(1,p 0x111ce6084207)] [])
theorem t65311_ok : checkTreeNode 11 72 9 [0,3,1,0,5,7,0,6,8,2] [] [] t65311 = true := by
  decide +kernel
def t65310 : CertTree := (.dual 10001 [(667,p 0x15292814938d14830a410b),(666,p 0x15292812938b14830a4107),(1334,p 0x149487),(666,p 0x3)] [])
theorem t65310_ok : checkTreeNode 11 72 9 [0,3,1,0,5,7,8,6,0,2] [] [] t65310 = true := by
  decide +kernel
def t65309 : CertTree := (.conflictDup 1 4 4 6)
theorem t65309_ok : checkTreeNode 11 72 9 [0,3,1,8,5,7,0,6,0,2] [] [] t65309 = true := by
  decide +kernel
def t65308 : CertTree := (.conflictDup 0 3 4 6)
theorem t65308_ok : checkTreeNode 11 72 9 [8,3,1,0,5,7,0,6,0,2] [] [] t65308 = true := by
  decide +kernel
def t65307 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f18830a410b),(2,p 0xa94941520e60e728d1483084109),(2,p 0xa94940f1ce60a4207),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t65307_ok : checkTreeNode 11 72 9 [0,3,1,0,5,7,0,6,0,2] [8] [] t65307 = true := by
  decide +kernel
def t65306 : CertTree := (.conflictDup 0 2 8 10)
theorem t65306_ok : checkTreeNode 11 72 9 [7,3,1,0,5,0,0,6,8,2] [] [] t65306 = true := by
  decide +kernel
def t65305 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e44831458a41852082102),(714,p 0x29291a318a)] [])
theorem t65305_ok : checkTreeNode 11 72 9 [7,3,1,0,5,0,8,6,0,2] [] [] t65305 = true := by
  decide +kernel
def t65304 : CertTree := (.branch false t104300 [(3,t104301),(6,t104302),(8,t104303)])
theorem t65304_ok : checkTreeNode 11 72 9 [7,3,1,0,5,8,0,6,0,2] [] [] t65304 = true := by
  dsimp only [t65304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104300_ok,t104301_ok,t104302_ok,t104303_ok]
  decide +kernel
def t65303 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t65303_ok : checkTreeNode 11 72 9 [7,3,1,8,5,0,0,6,0,2] [] [] t65303 = true := by
  decide +kernel
def t65302 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t65302_ok : checkTreeNode 11 72 9 [7,3,1,0,5,0,0,6,0,2] [8] [] t65302 = true := by
  decide +kernel
def t65301 : CertTree := (.dual 16 [(1,p 0x78e628b14830a4107),(1,p 0x78e628b1483084107),(1,p 0x78c628b1483084107),(5,p 0xc6303)] [])
theorem t65301_ok : checkTreeNode 11 72 9 [0,3,1,0,5,0,6,8,7,2] [] [] t65301 = true := by
  decide +kernel
def t65300 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c830e410b),(1429,p 0x108407),(2143,p 0x3)] [])
theorem t65300_ok : checkTreeNode 11 72 9 [0,3,1,0,5,8,6,0,7,2] [] [] t65300 = true := by
  decide +kernel
def t65299 : CertTree := (.conflictDup 2 4 8 10)
theorem t65299_ok : checkTreeNode 11 72 9 [0,3,1,8,5,0,6,0,7,2] [] [] t65299 = true := by
  decide +kernel
def t65298 : CertTree := (.advance 8 10 t104299)
theorem t65298_ok : checkTreeNode 11 72 9 [8,3,1,0,5,0,6,0,7,2] [] [] t65298 = true := by
  dsimp only [t65298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104299_ok]
  decide +kernel
def t65297 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t65297_ok : checkTreeNode 11 72 9 [0,3,1,0,5,0,6,0,7,2] [8] [] t65297 = true := by
  decide +kernel
def t65296 : CertTree := (.conflictDup 0 2 8 10)
theorem t65296_ok : checkTreeNode 11 72 9 [7,3,1,0,5,0,6,0,8,2] [] [] t65296 = true := by
  decide +kernel
def t65295 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e44831458a41852082102),(714,p 0x29291a318a)] [])
theorem t65295_ok : checkTreeNode 11 72 9 [7,3,1,0,5,0,6,8,0,2] [] [] t65295 = true := by
  decide +kernel
def t65294 : CertTree := (.branch false t104295 [(3,t104296),(7,t104297),(8,t104298)])
theorem t65294_ok : checkTreeNode 11 72 9 [7,3,1,0,5,8,6,0,0,2] [] [] t65294 = true := by
  dsimp only [t65294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104295_ok,t104296_ok,t104297_ok,t104298_ok]
  decide +kernel
def t65293 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t65293_ok : checkTreeNode 11 72 9 [7,3,1,8,5,0,6,0,0,2] [] [] t65293 = true := by
  decide +kernel
def t65292 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t65292_ok : checkTreeNode 11 72 9 [7,3,1,0,5,0,6,0,0,2] [8] [] t65292 = true := by
  decide +kernel
def t65291 : CertTree := (.conflictDup 0 3 8 10)
theorem t65291_ok : checkTreeNode 11 72 9 [6,3,1,0,5,0,0,7,8,2] [] [] t65291 = true := by
  decide +kernel
def t65290 : CertTree := (.advance 0 2 t104294)
theorem t65290_ok : checkTreeNode 11 72 9 [6,3,1,0,5,0,8,7,0,2] [] [] t65290 = true := by
  dsimp only [t65290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104294_ok]
  decide +kernel
def t65289 : CertTree := (.advance 0 2 t104293)
theorem t65289_ok : checkTreeNode 11 72 9 [6,3,1,0,5,8,0,7,0,2] [] [] t65289 = true := by
  dsimp only [t65289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104293_ok]
  decide +kernel
def t65288 : CertTree := (.conflictDup 0 2 2 4)
theorem t65288_ok : checkTreeNode 11 72 9 [6,3,1,8,5,0,0,7,0,2] [] [] t65288 = true := by
  decide +kernel
def t65287 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t65287_ok : checkTreeNode 11 72 9 [6,3,1,0,5,0,0,7,0,2] [8] [] t65287 = true := by
  decide +kernel
def t65286 : CertTree := (.conflictDup 0 3 8 10)
theorem t65286_ok : checkTreeNode 11 72 9 [6,3,1,0,5,0,7,0,8,2] [] [] t65286 = true := by
  decide +kernel
def t65285 : CertTree := (.advance 0 2 t104292)
theorem t65285_ok : checkTreeNode 11 72 9 [6,3,1,0,5,0,7,8,0,2] [] [] t65285 = true := by
  dsimp only [t65285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104292_ok]
  decide +kernel
def t65284 : CertTree := (.advance 0 2 t104291)
theorem t65284_ok : checkTreeNode 11 72 9 [6,3,1,0,5,8,7,0,0,2] [] [] t65284 = true := by
  dsimp only [t65284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104291_ok]
  decide +kernel
def t65283 : CertTree := (.conflictDup 0 2 2 4)
theorem t65283_ok : checkTreeNode 11 72 9 [6,3,1,8,5,0,7,0,0,2] [] [] t65283 = true := by
  decide +kernel
def t65282 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t65282_ok : checkTreeNode 11 72 9 [6,3,1,0,5,0,7,0,0,2] [8] [] t65282 = true := by
  decide +kernel
def t34357 : CertTree := (.dual 9 [(1,p 0x2239cc34b1483084107),(2,p 0x111ce61a4884187)] [])
theorem t34357_ok : checkTreeNode 11 72 8 [0,3,1,0,0,5,0,6,7,2] [] [] t34357 = true := by
  decide +kernel
def t34356 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c44f18830a410b),(3,p 0x2a52503c91083084107)] [])
theorem t34356_ok : checkTreeNode 11 72 8 [0,3,1,0,0,5,7,6,0,2] [] [] t34356 = true := by
  decide +kernel
def t34355 : CertTree := (.dual 10002 [(667,p 0xa94941524e610728d18830c4109),(666,p 0x54a4a088e73091083084107),(667,p 0x2a52504473984884187)] [])
theorem t34355_ok : checkTreeNode 11 72 8 [0,3,1,0,7,5,0,6,0,2] [] [] t34355 = true := by
  decide +kernel
def t34354 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t34354_ok : checkTreeNode 11 72 8 [0,3,1,7,0,5,0,6,0,2] [] [] t34354 = true := by
  decide +kernel
def t34353 : CertTree := (.branch false t65317 [(3,t65318),(4,t65319),(6,t65320),(8,t65321)])
theorem t34353_ok : checkTreeNode 11 72 8 [7,3,1,0,0,5,0,6,0,2] [] [] t34353 = true := by
  dsimp only [t34353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65317_ok,t65318_ok,t65319_ok,t65320_ok,t65321_ok]
  decide +kernel
def t34352 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f18830a410b),(2,p 0x1529282a41cc3cd1483084109),(2,p 0x2a52503c739868a4207),(1,p 0x14948739c5884205),(9,p 0x3)] [])
theorem t34352_ok : checkTreeNode 11 72 8 [0,3,1,0,0,5,0,6,0,2] [7] [] t34352 = true := by
  decide +kernel
def t34351 : CertTree := (.conflictDup 0 2 8 10)
theorem t34351_ok : checkTreeNode 11 72 8 [6,3,1,0,0,5,0,0,7,2] [] [] t34351 = true := by
  decide +kernel
def t34350 : CertTree := (.branch false t65312 [(3,t65313),(4,t65314),(6,t65315),(8,t65316)])
theorem t34350_ok : checkTreeNode 11 72 8 [6,3,1,0,0,5,0,7,0,2] [] [] t34350 = true := by
  dsimp only [t34350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65312_ok,t65313_ok,t65314_ok,t65315_ok,t65316_ok]
  decide +kernel
def t34349 : CertTree := (.dual 10002 [(182,p 0xaaa520e29062278e41862082902),(909,p 0x553210710830d24420c2104),(1636,p 0x2a890838d24420c2104),(1273,p 0x548420314a)] [])
theorem t34349_ok : checkTreeNode 11 72 8 [6,3,1,0,0,5,7,0,0,2] [] [] t34349 = true := by
  decide +kernel
def t34348 : CertTree := (.dual 10000 [(1111,p 0xaaa890730739468c41852082102),(1111,p 0xaa239ce),(3334,p 0x9a239ce)] [])
theorem t34348_ok : checkTreeNode 11 72 8 [6,3,1,0,7,5,0,0,0,2] [] [] t34348 = true := by
  decide +kernel
def t34347 : CertTree := (.dual 10001 [(1667,p 0x1555120e61a2948),(1666,p 0x1544f1ce61a2948)] [])
theorem t34347_ok : checkTreeNode 11 72 8 [6,3,1,7,0,5,0,0,0,2] [] [] t34347 = true := by
  decide +kernel
def t34346 : CertTree := (.dual 30 [(1,p 0x1555528e62278c41852082902),(2,p 0x1555520e61e68a41842082102),(2,p 0x1554f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t34346_ok : checkTreeNode 11 72 8 [6,3,1,0,0,5,0,0,0,2] [7] [] t34346 = true := by
  decide +kernel
def t34345 : CertTree := (.dual 9999 [(500,p 0x2a88e628b14830a4107),(833,p 0x2278c628b14830a4107),(2000,p 0x44d18c5084207)] [])
theorem t34345_ok : checkTreeNode 11 72 8 [0,3,1,0,5,0,0,7,6,2] [] [] t34345 = true := by
  decide +kernel
def t34344 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628b14830a4107),(3333,p 0xc6303),(1667,p 0x3)] [])
theorem t34344_ok : checkTreeNode 11 72 8 [0,3,1,0,5,0,7,0,6,2] [] [] t34344 = true := by
  decide +kernel
def t34343 : CertTree := (.dual 10004 [(286,p 0x55528e610728d18830c410b),(1143,p 0x5511ce60e728b14830a4107),(2571,p 0x88e7385)] [])
theorem t34343_ok : checkTreeNode 11 72 8 [0,3,1,0,5,7,0,0,6,2] [] [] t34343 = true := by
  decide +kernel
def t34342 : CertTree := (.conflictDup 2 4 8 10)
theorem t34342_ok : checkTreeNode 11 72 8 [0,3,1,7,5,0,0,0,6,2] [] [] t34342 = true := by
  decide +kernel
def t34341 : CertTree := (.dual 10002 [(1429,p 0x2a89e318a2c520c2904),(1428,p 0x113c63182108),(2857,p 0x89e318c),(1429,p 0x1e318c)] [])
theorem t34341_ok : checkTreeNode 11 72 8 [7,3,1,0,5,0,0,0,6,2] [] [] t34341 = true := by
  decide +kernel
def t34340 : CertTree := (.dual 30 [(1,p 0xaaaa90628f18830a410b),(2,p 0xaaa88e628d1483084109),(2,p 0x153cf18c50a4207),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t34340_ok : checkTreeNode 11 72 8 [0,3,1,0,5,0,0,0,6,2] [7] [] t34340 = true := by
  decide +kernel
def t34339 : CertTree := (.dual 9999 [(500,p 0x2a88e628b14830a4107),(833,p 0x2278c628b14830a4107),(2000,p 0x44d18c5084207)] [])
theorem t34339_ok : checkTreeNode 11 72 8 [0,3,1,0,5,0,0,6,7,2] [] [] t34339 = true := by
  decide +kernel
def t34338 : CertTree := (.dual 10003 [(1429,p 0xa94940a49c88e628b14830a4109),(714,p 0xa4a478c6287)] [])
theorem t34338_ok : checkTreeNode 11 72 8 [0,3,1,0,5,0,7,6,0,2] [] [] t34338 = true := by
  decide +kernel
def t34337 : CertTree := (.branch false t65307 [(0,t65308),(3,t65309),(6,t65310),(8,t65311)])
theorem t34337_ok : checkTreeNode 11 72 8 [0,3,1,0,5,7,0,6,0,2] [] [] t34337 = true := by
  dsimp only [t34337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65307_ok,t65308_ok,t65309_ok,t65310_ok,t65311_ok]
  decide +kernel
def t34336 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t34336_ok : checkTreeNode 11 72 8 [0,3,1,7,5,0,0,6,0,2] [] [] t34336 = true := by
  decide +kernel
def t34335 : CertTree := (.branch false t65302 [(3,t65303),(5,t65304),(6,t65305),(8,t65306)])
theorem t34335_ok : checkTreeNode 11 72 8 [7,3,1,0,5,0,0,6,0,2] [] [] t34335 = true := by
  dsimp only [t34335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65302_ok,t65303_ok,t65304_ok,t65305_ok,t65306_ok]
  decide +kernel
def t34334 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f18830a410b),(2,p 0x1529282a88e628d1483084109),(2,p 0x2a52503cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t34334_ok : checkTreeNode 11 72 8 [0,3,1,0,5,0,0,6,0,2] [7] [] t34334 = true := by
  decide +kernel
def t34333 : CertTree := (.branch false t65297 [(0,t65298),(3,t65299),(5,t65300),(7,t65301)])
theorem t34333_ok : checkTreeNode 11 72 8 [0,3,1,0,5,0,6,0,7,2] [] [] t34333 = true := by
  dsimp only [t34333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65297_ok,t65298_ok,t65299_ok,t65300_ok,t65301_ok]
  decide +kernel
def t34332 : CertTree := (.dual 10003 [(1429,p 0xa94940a49c88e628b14830a4109),(714,p 0xa4a478c6287)] [])
theorem t34332_ok : checkTreeNode 11 72 8 [0,3,1,0,5,0,6,7,0,2] [] [] t34332 = true := by
  decide +kernel
def t34331 : CertTree := (.dual 9999 [(154,p 0xaaa520e290614828f1c830e410d),(308,p 0xaaa520e290612828f1c830e410d),(153,p 0xaaa520e290612828f18830c410b),(923,p 0x5512107084207),(308,p 0x152108084207),(923,p 0xa908407)] [])
theorem t34331_ok : checkTreeNode 11 72 8 [0,3,1,0,5,7,6,0,0,2] [] [] t34331 = true := by
  decide +kernel
def t34330 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t34330_ok : checkTreeNode 11 72 8 [0,3,1,7,5,0,6,0,0,2] [] [] t34330 = true := by
  decide +kernel
def t34329 : CertTree := (.branch false t65292 [(3,t65293),(5,t65294),(7,t65295),(8,t65296)])
theorem t34329_ok : checkTreeNode 11 72 8 [7,3,1,0,5,0,6,0,0,2] [] [] t34329 = true := by
  dsimp only [t34329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65292_ok,t65293_ok,t65294_ok,t65295_ok,t65296_ok]
  decide +kernel
def t34328 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t34328_ok : checkTreeNode 11 72 8 [0,3,1,0,5,0,6,0,0,2] [7] [] t34328 = true := by
  decide +kernel
def t34327 : CertTree := (.conflictDup 0 2 8 10)
theorem t34327_ok : checkTreeNode 11 72 8 [6,3,1,0,5,0,0,0,7,2] [] [] t34327 = true := by
  decide +kernel
def t34326 : CertTree := (.branch false t65287 [(3,t65288),(5,t65289),(6,t65290),(8,t65291)])
theorem t34326_ok : checkTreeNode 11 72 8 [6,3,1,0,5,0,0,7,0,2] [] [] t34326 = true := by
  dsimp only [t34326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65287_ok,t65288_ok,t65289_ok,t65290_ok,t65291_ok]
  decide +kernel
def t34325 : CertTree := (.branch false t65282 [(3,t65283),(5,t65284),(7,t65285),(8,t65286)])
theorem t34325_ok : checkTreeNode 11 72 8 [6,3,1,0,5,0,7,0,0,2] [] [] t34325 = true := by
  dsimp only [t34325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65282_ok,t65283_ok,t65284_ok,t65285_ok,t65286_ok]
  decide +kernel
def t34324 : CertTree := (.dual 10000 [(909,p 0xaaaa90730839468c41862082902),(2273,p 0xaa239ce)] [])
theorem t34324_ok : checkTreeNode 11 72 8 [6,3,1,0,5,7,0,0,0,2] [] [] t34324 = true := by
  decide +kernel
def t34323 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t34323_ok : checkTreeNode 11 72 8 [6,3,1,7,5,0,0,0,0,2] [] [] t34323 = true := by
  decide +kernel
def t34322 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t34322_ok : checkTreeNode 11 72 8 [6,3,1,0,5,0,0,0,0,2] [7] [] t34322 = true := by
  decide +kernel
def t15213 : CertTree := (.dual 10004 [(455,p 0xaaa51cc44d18830c4109),(2727,p 0x4cf1ce61a4884187)] [])
theorem t15213_ok : checkTreeNode 11 72 7 [0,3,1,0,0,5,0,0,6,2] [] [] t15213 = true := by
  decide +kernel
def t15212 : CertTree := (.branch false t34352 [(0,t34353),(3,t34354),(4,t34355),(6,t34356),(8,t34357)])
theorem t15212_ok : checkTreeNode 11 72 7 [0,3,1,0,0,5,0,6,0,2] [] [] t15212 = true := by
  dsimp only [t15212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34352_ok,t34353_ok,t34354_ok,t34355_ok,t34356_ok,t34357_ok]
  decide +kernel
def t15211 : CertTree := (.dual 9999 [(204,p 0x1554a41c520c44f18830c4109),(612,p 0x1554841c420c3c91083084107),(408,p 0x154c841c420c3c91083084107),(613,p 0xaa6420e3c91083084107),(714,p 0x2a42103491083084107),(714,p 0x5484206884207)] [])
theorem t15211_ok : checkTreeNode 11 72 7 [0,3,1,0,0,5,6,0,0,2] [] [] t15211 = true := by
  decide +kernel
def t15210 : CertTree := (.dual 11 [(1,p 0x1555524e610728d18830c410b),(2,p 0x2a88e7387)] [])
theorem t15210_ok : checkTreeNode 11 72 7 [0,3,1,0,6,5,0,0,0,2] [] [] t15210 = true := by
  decide +kernel
def t15209 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a30a510b),(2,p 0xaaaa90730f18a40a5189),(2,p 0x5553c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t15209_ok : checkTreeNode 11 72 7 [0,3,1,6,0,5,0,0,0,2] [] [] t15209 = true := by
  decide +kernel
def t15208 : CertTree := (.branch false t34346 [(3,t34347),(4,t34348),(6,t34349),(7,t34350),(8,t34351)])
theorem t15208_ok : checkTreeNode 11 72 7 [6,3,1,0,0,5,0,0,0,2] [] [] t15208 = true := by
  dsimp only [t15208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34346_ok,t34347_ok,t34348_ok,t34349_ok,t34350_ok,t34351_ok]
  decide +kernel
def t15207 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44f18830a410b),(2,p 0x2aaaa41cc3cd1483084109),(2,p 0x5553c739868a4207),(1,p 0x14948739c5884205),(9,p 0x3)] [])
theorem t15207_ok : checkTreeNode 11 72 7 [0,3,1,0,0,5,0,0,0,2] [6] [] t15207 = true := by
  decide +kernel
def t15206 : CertTree := (.branch false t34340 [(0,t34341),(3,t34342),(5,t34343),(6,t34344),(7,t34345)])
theorem t15206_ok : checkTreeNode 11 72 7 [0,3,1,0,5,0,0,0,6,2] [] [] t15206 = true := by
  dsimp only [t15206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34340_ok,t34341_ok,t34342_ok,t34343_ok,t34344_ok,t34345_ok]
  decide +kernel
def t15205 : CertTree := (.branch false t34334 [(0,t34335),(3,t34336),(5,t34337),(6,t34338),(8,t34339)])
theorem t15205_ok : checkTreeNode 11 72 7 [0,3,1,0,5,0,0,6,0,2] [] [] t15205 = true := by
  dsimp only [t15205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34334_ok,t34335_ok,t34336_ok,t34337_ok,t34338_ok,t34339_ok]
  decide +kernel
def t15204 : CertTree := (.branch false t34328 [(0,t34329),(3,t34330),(5,t34331),(7,t34332),(8,t34333)])
theorem t15204_ok : checkTreeNode 11 72 7 [0,3,1,0,5,0,6,0,0,2] [] [] t15204 = true := by
  dsimp only [t15204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34328_ok,t34329_ok,t34330_ok,t34331_ok,t34332_ok,t34333_ok]
  decide +kernel
def t15203 : CertTree := (.dual 11 [(1,p 0x1555524e610728d18830c410b),(2,p 0x2a88e7387)] [])
theorem t15203_ok : checkTreeNode 11 72 7 [0,3,1,0,5,6,0,0,0,2] [] [] t15203 = true := by
  decide +kernel
def t15202 : CertTree := (.dual 30 [(1,p 0xaaaaaa418a1cc40c618b),(2,p 0x5555511cc50c6209),(2,p 0x2aa9e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t15202_ok : checkTreeNode 11 72 7 [0,3,1,6,5,0,0,0,0,2] [] [] t15202 = true := by
  decide +kernel
def t15201 : CertTree := (.branch false t34322 [(3,t34323),(5,t34324),(6,t34325),(7,t34326),(8,t34327)])
theorem t15201_ok : checkTreeNode 11 72 7 [6,3,1,0,5,0,0,0,0,2] [] [] t15201 = true := by
  dsimp only [t15201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34322_ok,t34323_ok,t34324_ok,t34325_ok,t34326_ok,t34327_ok]
  decide +kernel
def t15200 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f18830a410b),(2,p 0x2aaaa88e628d1483084109),(2,p 0x5553cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t15200_ok : checkTreeNode 11 72 7 [0,3,1,0,5,0,0,0,0,2] [6] [] t15200 = true := by
  decide +kernel
def t5176 : CertTree := (.branch false t15207 [(0,t15208),(3,t15209),(4,t15210),(6,t15211),(7,t15212),(8,t15213)])
theorem t5176_ok : checkTreeNode 11 72 6 [0,3,1,0,0,5,0,0,0,2] [] [] t5176 = true := by
  dsimp only [t5176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15207_ok,t15208_ok,t15209_ok,t15210_ok,t15211_ok,t15212_ok,t15213_ok]
  decide +kernel
def t5175 : CertTree := (.branch false t15200 [(0,t15201),(3,t15202),(5,t15203),(6,t15204),(7,t15205),(8,t15206)])
theorem t5175_ok : checkTreeNode 11 72 6 [0,3,1,0,5,0,0,0,0,2] [] [] t5175 = true := by
  dsimp only [t5175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15200_ok,t15201_ok,t15202_ok,t15203_ok,t15204_ok,t15205_ok,t15206_ok]
  decide +kernel
end Pure11L72
