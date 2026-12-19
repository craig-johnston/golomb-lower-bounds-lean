import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210526 : CertTree := (.conflictDup 0 4 7 11)
theorem t210526_ok : checkTreeNode 12 85 17 [1,9,3,15,5,14,7,4,16,6,2] [] [] t210526 = true := by
  decide +kernel
def t210525 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210525_ok : checkTreeNode 12 85 17 [1,9,3,15,5,14,7,4,0,6,2] [16] [] t210525 = true := by
  decide +kernel
def t209151 : CertTree := (.conflictDup 5 8 8 10)
theorem t209151_ok : checkTreeNode 12 85 16 [1,10,3,0,7,12,5,4,15,6,2] [] [] t209151 = true := by
  decide +kernel
def t209150 : CertTree := (.conflictDup 1 4 4 8)
theorem t209150_ok : checkTreeNode 12 85 16 [1,10,3,15,7,12,5,4,0,6,2] [] [] t209150 = true := by
  decide +kernel
def t209149 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209149_ok : checkTreeNode 12 85 16 [1,10,3,0,7,12,5,4,0,6,2] [15] [] t209149 = true := by
  decide +kernel
def t209148 : CertTree := (.conflictDup 5 7 8 10)
theorem t209148_ok : checkTreeNode 12 85 16 [1,9,3,0,5,14,7,4,15,6,2] [] [] t209148 = true := by
  decide +kernel
def t209147 : CertTree := (.branch false t210525 [(8,t210526)])
theorem t209147_ok : checkTreeNode 12 85 16 [1,9,3,15,5,14,7,4,0,6,2] [] [] t209147 = true := by
  dsimp only [t209147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210525_ok,t210526_ok]
  decide +kernel
def t209146 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209146_ok : checkTreeNode 12 85 16 [1,9,3,0,5,14,7,4,0,6,2] [15] [] t209146 = true := by
  decide +kernel
def t204765 : CertTree := (.branch false t209149 [(3,t209150),(8,t209151)])
theorem t204765_ok : checkTreeNode 12 85 15 [1,10,3,0,7,12,5,4,0,6,2] [] [] t204765 = true := by
  dsimp only [t204765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209149_ok,t209150_ok,t209151_ok]
  decide +kernel
def t204764 : CertTree := (.conflictDup 5 8 8 11)
theorem t204764_ok : checkTreeNode 12 85 15 [1,6,3,0,11,5,14,4,8,13,2] [] [] t204764 = true := by
  decide +kernel
def t204763 : CertTree := (.conflictDup 1 4 8 11)
theorem t204763_ok : checkTreeNode 12 85 15 [1,6,3,14,11,5,0,4,8,13,2] [] [] t204763 = true := by
  decide +kernel
def t204762 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t204762_ok : checkTreeNode 12 85 15 [1,6,3,0,11,5,0,4,8,13,2] [14] [] t204762 = true := by
  decide +kernel
def t204761 : CertTree := (.dual 8 [(1,p 0x44831458a41852082902),(2,p 0x318c)] [])
theorem t204761_ok : checkTreeNode 12 85 15 [1,9,3,0,5,0,7,4,14,6,2] [] [] t204761 = true := by
  decide +kernel
def t204760 : CertTree := (.branch false t209146 [(3,t209147),(8,t209148)])
theorem t204760_ok : checkTreeNode 12 85 15 [1,9,3,0,5,14,7,4,0,6,2] [] [] t204760 = true := by
  dsimp only [t204760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209146_ok,t209147_ok,t209148_ok]
  decide +kernel
def t204759 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062863103186),(1,p 0x318c)] [])
theorem t204759_ok : checkTreeNode 12 85 15 [1,9,3,14,5,0,7,4,0,6,2] [] [] t204759 = true := by
  decide +kernel
def t204758 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t204758_ok : checkTreeNode 12 85 15 [1,9,3,0,5,0,7,4,0,6,2] [14] [] t204758 = true := by
  decide +kernel
def t193682 : CertTree := (.advance 0 3 t204765)
theorem t193682_ok : checkTreeNode 12 85 14 [1,10,3,0,7,12,5,4,0,6,2] [] [] t193682 = true := by
  dsimp only [t193682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204765_ok]
  decide +kernel
def t193681 : CertTree := (.branch false t204762 [(3,t204763),(6,t204764)])
theorem t193681_ok : checkTreeNode 12 85 14 [1,6,3,0,11,5,0,4,8,13,2] [] [] t193681 = true := by
  dsimp only [t193681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204762_ok,t204763_ok,t204764_ok]
  decide +kernel
def t193680 : CertTree := (.dual 9998 [(833,p 0xb96a48b52068a41852082902),(2500,p 0xb5282108)] [])
theorem t193680_ok : checkTreeNode 12 85 14 [1,6,3,0,11,5,13,4,8,0,2] [] [] t193680 = true := by
  decide +kernel
def t193679 : CertTree := (.conflictDup 2 4 4 6)
theorem t193679_ok : checkTreeNode 12 85 14 [1,6,3,13,11,5,0,4,8,0,2] [] [] t193679 = true := by
  decide +kernel
def t193678 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t193678_ok : checkTreeNode 12 85 14 [1,6,3,0,11,5,0,4,8,0,2] [13] [] t193678 = true := by
  decide +kernel
def t193677 : CertTree := (.branch false t204758 [(3,t204759),(5,t204760),(8,t204761)])
theorem t193677_ok : checkTreeNode 12 85 14 [1,9,3,0,5,0,7,4,0,6,2] [] [] t193677 = true := by
  dsimp only [t193677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204758_ok,t204759_ok,t204760_ok,t204761_ok]
  decide +kernel
def t171569 : CertTree := (.dual 8 [(1,p 0x44831458a41852082902),(2,p 0x318c)] [])
theorem t171569_ok : checkTreeNode 12 85 13 [1,10,3,0,7,0,5,4,12,6,2] [] [] t171569 = true := by
  decide +kernel
def t171568 : CertTree := (.advance 1 3 t193682)
theorem t171568_ok : checkTreeNode 12 85 13 [1,10,3,0,7,12,5,4,0,6,2] [] [] t171568 = true := by
  dsimp only [t171568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193682_ok]
  decide +kernel
def t171567 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143188),(2,p 0x318c)] [])
theorem t171567_ok : checkTreeNode 12 85 13 [1,10,3,12,7,0,5,4,0,6,2] [] [] t171567 = true := by
  decide +kernel
def t171566 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t171566_ok : checkTreeNode 12 85 13 [1,10,3,0,7,0,5,4,0,6,2] [12] [] t171566 = true := by
  decide +kernel
def t171565 : CertTree := (.conflictDup 5 8 8 11)
theorem t171565_ok : checkTreeNode 12 85 13 [1,0,3,7,0,11,5,4,12,6,2] [] [] t171565 = true := by
  decide +kernel
def t171564 : CertTree := (.dual 9998 [(707,p 0x5cb4a05a4e2526162882),(115,p 0x5cb4a05a4e2526122082),(181,p 0x2e5a502d27122082),(148,p 0x25290e1882),(148,p 0xe1882),(691,p 0xa1082)] [])
theorem t171564_ok : checkTreeNode 12 85 13 [1,0,3,7,12,11,5,4,0,6,2] [] [] t171564 = true := by
  decide +kernel
def t171563 : CertTree := (.conflictDup 0 3 5 7)
theorem t171563_ok : checkTreeNode 12 85 13 [1,12,3,7,0,11,5,4,0,6,2] [] [] t171563 = true := by
  decide +kernel
def t171562 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t171562_ok : checkTreeNode 12 85 13 [1,0,3,7,0,11,5,4,0,6,2] [12] [] t171562 = true := by
  decide +kernel
def t171561 : CertTree := (.branch false t193678 [(3,t193679),(6,t193680),(9,t193681)])
theorem t171561_ok : checkTreeNode 12 85 13 [1,6,3,0,11,5,0,4,8,0,2] [] [] t171561 = true := by
  dsimp only [t171561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193678_ok,t193679_ok,t193680_ok,t193681_ok]
  decide +kernel
def t171560 : CertTree := (.advance 0 3 t193677)
theorem t171560_ok : checkTreeNode 12 85 13 [1,9,3,0,5,0,7,4,0,6,2] [] [] t171560 = true := by
  dsimp only [t171560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193677_ok]
  decide +kernel
def t136803 : CertTree := (.conflictDup 5 8 8 11)
theorem t136803_ok : checkTreeNode 12 85 12 [1,0,3,0,7,10,5,4,11,6,2] [] [] t136803 = true := by
  decide +kernel
def t136802 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t136802_ok : checkTreeNode 12 85 12 [1,0,3,11,7,10,5,4,0,6,2] [] [] t136802 = true := by
  decide +kernel
def t136801 : CertTree := (.conflictDup 0 3 5 7)
theorem t136801_ok : checkTreeNode 12 85 12 [1,11,3,0,7,10,5,4,0,6,2] [] [] t136801 = true := by
  decide +kernel
def t136800 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t136800_ok : checkTreeNode 12 85 12 [1,0,3,0,7,10,5,4,0,6,2] [11] [] t136800 = true := by
  decide +kernel
def t136799 : CertTree := (.branch false t171566 [(3,t171567),(5,t171568),(8,t171569)])
theorem t136799_ok : checkTreeNode 12 85 12 [1,10,3,0,7,0,5,4,0,6,2] [] [] t136799 = true := by
  dsimp only [t136799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171566_ok,t171567_ok,t171568_ok,t171569_ok]
  decide +kernel
def t136798 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t136798_ok : checkTreeNode 12 85 12 [1,0,3,7,0,0,5,4,11,6,2] [] [] t136798 = true := by
  decide +kernel
def t136797 : CertTree := (.branch false t171562 [(1,t171563),(4,t171564),(8,t171565)])
theorem t136797_ok : checkTreeNode 12 85 12 [1,0,3,7,0,11,5,4,0,6,2] [] [] t136797 = true := by
  dsimp only [t136797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171562_ok,t171563_ok,t171564_ok,t171565_ok]
  decide +kernel
def t136796 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398818c3162882)] [])
theorem t136796_ok : checkTreeNode 12 85 12 [1,0,3,7,11,0,5,4,0,6,2] [] [] t136796 = true := by
  decide +kernel
def t136795 : CertTree := (.dual 10000 [(1111,p 0x172d281693913c52902946),(4445,p 0x1a294a)] [])
theorem t136795_ok : checkTreeNode 12 85 12 [1,11,3,7,0,0,5,4,0,6,2] [] [] t136795 = true := by
  decide +kernel
def t136794 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t136794_ok : checkTreeNode 12 85 12 [1,0,3,7,0,0,5,4,0,6,2] [11] [] t136794 = true := by
  decide +kernel
def t136793 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t136793_ok : checkTreeNode 12 85 12 [1,0,3,7,0,5,9,4,11,6,2] [] [] t136793 = true := by
  decide +kernel
def t136792 : CertTree := (.conflictDup 3 5 5 8)
theorem t136792_ok : checkTreeNode 12 85 12 [1,0,3,7,11,5,9,4,0,6,2] [] [] t136792 = true := by
  decide +kernel
def t136791 : CertTree := (.conflictDup 1 3 5 7)
theorem t136791_ok : checkTreeNode 12 85 12 [1,11,3,7,0,5,9,4,0,6,2] [] [] t136791 = true := by
  decide +kernel
def t136790 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t136790_ok : checkTreeNode 12 85 12 [1,0,3,7,0,5,9,4,0,6,2] [11] [] t136790 = true := by
  decide +kernel
def t136789 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t136789_ok : checkTreeNode 12 85 12 [1,6,3,0,0,5,0,4,8,11,2] [] [] t136789 = true := by
  decide +kernel
def t136788 : CertTree := (.dual 5 [(1,p 0x2e5a9229481e58841842082102)] [])
theorem t136788_ok : checkTreeNode 12 85 12 [1,6,3,0,0,5,11,4,8,0,2] [] [] t136788 = true := by
  decide +kernel
def t136787 : CertTree := (.advance 7 9 t171561)
theorem t136787_ok : checkTreeNode 12 85 12 [1,6,3,0,11,5,0,4,8,0,2] [] [] t136787 = true := by
  dsimp only [t136787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171561_ok]
  decide +kernel
def t136786 : CertTree := (.dual 10003 [(556,p 0xb96a48b520992730f18a40a51852882942),(1111,p 0x2e5a922d482641cc3462902946)] [])
theorem t136786_ok : checkTreeNode 12 85 12 [1,6,3,11,0,5,0,4,8,0,2] [] [] t136786 = true := by
  decide +kernel
def t136785 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t136785_ok : checkTreeNode 12 85 12 [1,6,3,0,0,5,0,4,8,0,2] [11] [] t136785 = true := by
  decide +kernel
def t136784 : CertTree := (.advance 1 3 t171560)
theorem t136784_ok : checkTreeNode 12 85 12 [1,9,3,0,5,0,7,4,0,6,2] [] [] t136784 = true := by
  dsimp only [t136784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171560_ok]
  decide +kernel
def t98182 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t98182_ok : checkTreeNode 12 85 11 [1,0,3,0,7,0,5,4,10,6,2] [] [] t98182 = true := by
  decide +kernel
def t98181 : CertTree := (.branch false t136800 [(1,t136801),(3,t136802),(8,t136803)])
theorem t98181_ok : checkTreeNode 12 85 11 [1,0,3,0,7,10,5,4,0,6,2] [] [] t98181 = true := by
  dsimp only [t98181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136800_ok,t136801_ok,t136802_ok,t136803_ok]
  decide +kernel
def t98180 : CertTree := (.dual 10002 [(818,p 0x5cb4a05a4e44831439881cc3162882),(91,p 0x172d281693911cc5162882),(455,p 0xb92940f18c5122082)] [])
theorem t98180_ok : checkTreeNode 12 85 11 [1,0,3,10,7,0,5,4,0,6,2] [] [] t98180 = true := by
  decide +kernel
def t98179 : CertTree := (.advance 0 2 t136799)
theorem t98179_ok : checkTreeNode 12 85 11 [1,10,3,0,7,0,5,4,0,6,2] [] [] t98179 = true := by
  dsimp only [t98179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136799_ok]
  decide +kernel
def t98178 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t98178_ok : checkTreeNode 12 85 11 [1,0,3,0,7,0,5,4,0,6,2] [10] [] t98178 = true := by
  decide +kernel
def t98177 : CertTree := (.branch false t136794 [(1,t136795),(4,t136796),(5,t136797),(8,t136798)])
theorem t98177_ok : checkTreeNode 12 85 11 [1,0,3,7,0,0,5,4,0,6,2] [] [] t98177 = true := by
  dsimp only [t98177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136794_ok,t136795_ok,t136796_ok,t136797_ok,t136798_ok]
  decide +kernel
def t98176 : CertTree := (.conflictDup 5 8 8 11)
theorem t98176_ok : checkTreeNode 12 85 11 [1,0,3,0,7,5,9,4,10,6,2] [] [] t98176 = true := by
  decide +kernel
def t98175 : CertTree := (.conflictDup 2 4 6 8)
theorem t98175_ok : checkTreeNode 12 85 11 [1,0,3,10,7,5,9,4,0,6,2] [] [] t98175 = true := by
  decide +kernel
def t98174 : CertTree := (.conflictDup 1 3 6 8)
theorem t98174_ok : checkTreeNode 12 85 11 [1,10,3,0,7,5,9,4,0,6,2] [] [] t98174 = true := by
  decide +kernel
def t98173 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98173_ok : checkTreeNode 12 85 11 [1,0,3,0,7,5,9,4,0,6,2] [10] [] t98173 = true := by
  decide +kernel
def t98172 : CertTree := (.branch false t136790 [(1,t136791),(4,t136792),(8,t136793)])
theorem t98172_ok : checkTreeNode 12 85 11 [1,0,3,7,0,5,9,4,0,6,2] [] [] t98172 = true := by
  dsimp only [t98172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136790_ok,t136791_ok,t136792_ok,t136793_ok]
  decide +kernel
def t98171 : CertTree := (.branch false t136785 [(3,t136786),(4,t136787),(6,t136788),(9,t136789)])
theorem t98171_ok : checkTreeNode 12 85 11 [1,6,3,0,0,5,0,4,8,0,2] [] [] t98171 = true := by
  dsimp only [t98171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136785_ok,t136786_ok,t136787_ok,t136788_ok,t136789_ok]
  decide +kernel
def t98170 : CertTree := (.conflictDup 5 7 8 10)
theorem t98170_ok : checkTreeNode 12 85 11 [1,0,3,0,5,9,7,4,10,6,2] [] [] t98170 = true := by
  decide +kernel
def t98169 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t98169_ok : checkTreeNode 12 85 11 [1,0,3,10,5,9,7,4,0,6,2] [] [] t98169 = true := by
  decide +kernel
def t98168 : CertTree := (.conflictDup 0 2 6 8)
theorem t98168_ok : checkTreeNode 12 85 11 [1,10,3,0,5,9,7,4,0,6,2] [] [] t98168 = true := by
  decide +kernel
def t98167 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98167_ok : checkTreeNode 12 85 11 [1,0,3,0,5,9,7,4,0,6,2] [10] [] t98167 = true := by
  decide +kernel
def t98166 : CertTree := (.advance 6 8 t136784)
theorem t98166_ok : checkTreeNode 12 85 11 [1,9,3,0,5,0,7,4,0,6,2] [] [] t98166 = true := by
  dsimp only [t98166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136784_ok]
  decide +kernel
def t98165 : CertTree := (.conflictDup 5 7 8 10)
theorem t98165_ok : checkTreeNode 12 85 11 [1,0,3,0,5,7,9,4,10,6,2] [] [] t98165 = true := by
  decide +kernel
def t98164 : CertTree := (.conflictDup 2 4 6 8)
theorem t98164_ok : checkTreeNode 12 85 11 [1,0,3,10,5,7,9,4,0,6,2] [] [] t98164 = true := by
  decide +kernel
def t98163 : CertTree := (.conflictDup 1 3 6 8)
theorem t98163_ok : checkTreeNode 12 85 11 [1,10,3,0,5,7,9,4,0,6,2] [] [] t98163 = true := by
  decide +kernel
def t98162 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98162_ok : checkTreeNode 12 85 11 [1,0,3,0,5,7,9,4,0,6,2] [10] [] t98162 = true := by
  decide +kernel
def t60355 : CertTree := (.branch false t98178 [(1,t98179),(3,t98180),(5,t98181),(8,t98182)])
theorem t60355_ok : checkTreeNode 12 85 10 [1,0,3,0,7,0,5,4,0,6,2] [] [] t60355 = true := by
  dsimp only [t60355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98178_ok,t98179_ok,t98180_ok,t98181_ok,t98182_ok]
  decide +kernel
def t60354 : CertTree := (.advance 2 4 t98177)
theorem t60354_ok : checkTreeNode 12 85 10 [1,0,3,7,0,0,5,4,0,6,2] [] [] t60354 = true := by
  dsimp only [t60354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98177_ok]
  decide +kernel
def t60353 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t60353_ok : checkTreeNode 12 85 10 [1,0,3,0,0,5,7,4,9,6,2] [] [] t60353 = true := by
  decide +kernel
def t60352 : CertTree := (.dual 9999 [(283,p 0x5cb4a05a4e2d2614929120831a3082),(566,p 0x2e5a50292712930d1883122082),(943,p 0x4a5210840e1882)] [])
theorem t60352_ok : checkTreeNode 12 85 10 [1,0,3,0,9,5,7,4,0,6,2] [] [] t60352 = true := by
  decide +kernel
def t60351 : CertTree := (.conflictDup 2 4 5 7)
theorem t60351_ok : checkTreeNode 12 85 10 [1,0,3,9,0,5,7,4,0,6,2] [] [] t60351 = true := by
  decide +kernel
def t60350 : CertTree := (.conflictDup 1 3 5 7)
theorem t60350_ok : checkTreeNode 12 85 10 [1,9,3,0,0,5,7,4,0,6,2] [] [] t60350 = true := by
  decide +kernel
def t60349 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t60349_ok : checkTreeNode 12 85 10 [1,0,3,0,0,5,7,4,0,6,2] [9] [] t60349 = true := by
  decide +kernel
def t60348 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t60348_ok : checkTreeNode 12 85 10 [1,0,3,0,7,5,0,4,9,6,2] [] [] t60348 = true := by
  decide +kernel
def t60347 : CertTree := (.branch false t98173 [(1,t98174),(3,t98175),(8,t98176)])
theorem t60347_ok : checkTreeNode 12 85 10 [1,0,3,0,7,5,9,4,0,6,2] [] [] t60347 = true := by
  dsimp only [t60347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98173_ok,t98174_ok,t98175_ok,t98176_ok]
  decide +kernel
def t60346 : CertTree := (.conflictDup 2 4 4 6)
theorem t60346_ok : checkTreeNode 12 85 10 [1,0,3,9,7,5,0,4,0,6,2] [] [] t60346 = true := by
  decide +kernel
def t60345 : CertTree := (.conflictDup 1 3 4 6)
theorem t60345_ok : checkTreeNode 12 85 10 [1,9,3,0,7,5,0,4,0,6,2] [] [] t60345 = true := by
  decide +kernel
def t60344 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t60344_ok : checkTreeNode 12 85 10 [1,0,3,0,7,5,0,4,0,6,2] [9] [] t60344 = true := by
  decide +kernel
def t60343 : CertTree := (.dual 10000 [(60,p 0x1320e61e39481ca3162882),(181,p 0x1320e61e39481ca3122082),(1024,p 0x1320e61e314814a3122082),(181,p 0x1120e61e314814a3122082),(120,p 0x88e730d14a4122082),(121,p 0x2239cc14a50e1882)] [])
theorem t60343_ok : checkTreeNode 12 85 10 [1,0,3,7,0,5,0,4,9,6,2] [] [] t60343 = true := by
  decide +kernel
def t60342 : CertTree := (.advance 2 4 t98172)
theorem t60342_ok : checkTreeNode 12 85 10 [1,0,3,7,0,5,9,4,0,6,2] [] [] t60342 = true := by
  dsimp only [t60342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98172_ok]
  decide +kernel
def t60341 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t60341_ok : checkTreeNode 12 85 10 [1,0,3,7,9,5,0,4,0,6,2] [] [] t60341 = true := by
  decide +kernel
def t60340 : CertTree := (.conflictDup 0 2 2 4)
theorem t60340_ok : checkTreeNode 12 85 10 [1,9,3,7,0,5,0,4,0,6,2] [] [] t60340 = true := by
  decide +kernel
def t60339 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t60339_ok : checkTreeNode 12 85 10 [1,0,3,7,0,5,0,4,0,6,2] [9] [] t60339 = true := by
  decide +kernel
def t60338 : CertTree := (.advance 0 3 t98171)
theorem t60338_ok : checkTreeNode 12 85 10 [1,6,3,0,0,5,0,4,8,0,2] [] [] t60338 = true := by
  dsimp only [t60338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98171_ok]
  decide +kernel
def t60337 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t60337_ok : checkTreeNode 12 85 10 [1,0,3,0,5,0,7,4,9,6,2] [] [] t60337 = true := by
  decide +kernel
def t60336 : CertTree := (.branch false t98167 [(1,t98168),(3,t98169),(8,t98170)])
theorem t60336_ok : checkTreeNode 12 85 10 [1,0,3,0,5,9,7,4,0,6,2] [] [] t60336 = true := by
  dsimp only [t60336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98167_ok,t98168_ok,t98169_ok,t98170_ok]
  decide +kernel
def t60335 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t60335_ok : checkTreeNode 12 85 10 [1,0,3,9,5,0,7,4,0,6,2] [] [] t60335 = true := by
  decide +kernel
def t60334 : CertTree := (.advance 0 2 t98166)
theorem t60334_ok : checkTreeNode 12 85 10 [1,9,3,0,5,0,7,4,0,6,2] [] [] t60334 = true := by
  dsimp only [t60334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98166_ok]
  decide +kernel
def t60333 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t60333_ok : checkTreeNode 12 85 10 [1,0,3,0,5,0,7,4,0,6,2] [9] [] t60333 = true := by
  decide +kernel
def t60332 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t60332_ok : checkTreeNode 12 85 10 [1,0,3,0,5,7,0,4,9,6,2] [] [] t60332 = true := by
  decide +kernel
def t60331 : CertTree := (.branch false t98162 [(1,t98163),(3,t98164),(8,t98165)])
theorem t60331_ok : checkTreeNode 12 85 10 [1,0,3,0,5,7,9,4,0,6,2] [] [] t60331 = true := by
  dsimp only [t60331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98162_ok,t98163_ok,t98164_ok,t98165_ok]
  decide +kernel
def t60330 : CertTree := (.conflictDup 2 4 4 6)
theorem t60330_ok : checkTreeNode 12 85 10 [1,0,3,9,5,7,0,4,0,6,2] [] [] t60330 = true := by
  decide +kernel
def t60329 : CertTree := (.conflictDup 1 3 4 6)
theorem t60329_ok : checkTreeNode 12 85 10 [1,9,3,0,5,7,0,4,0,6,2] [] [] t60329 = true := by
  decide +kernel
def t60328 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t60328_ok : checkTreeNode 12 85 10 [1,0,3,0,5,7,0,4,0,6,2] [9] [] t60328 = true := by
  decide +kernel
def t32007 : CertTree := (.advance 6 8 t60355)
theorem t32007_ok : checkTreeNode 12 85 9 [1,0,3,0,7,0,5,4,0,6,2] [] [] t32007 = true := by
  dsimp only [t32007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60355_ok]
  decide +kernel
def t32006 : CertTree := (.advance 6 8 t60354)
theorem t32006_ok : checkTreeNode 12 85 9 [1,0,3,7,0,0,5,4,0,6,2] [] [] t32006 = true := by
  dsimp only [t32006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60354_ok]
  decide +kernel
def t32005 : CertTree := (.branch false t60349 [(1,t60350),(3,t60351),(4,t60352),(8,t60353)])
theorem t32005_ok : checkTreeNode 12 85 9 [1,0,3,0,0,5,7,4,0,6,2] [] [] t32005 = true := by
  dsimp only [t32005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60349_ok,t60350_ok,t60351_ok,t60352_ok,t60353_ok]
  decide +kernel
def t32004 : CertTree := (.branch false t60344 [(1,t60345),(3,t60346),(6,t60347),(8,t60348)])
theorem t32004_ok : checkTreeNode 12 85 9 [1,0,3,0,7,5,0,4,0,6,2] [] [] t32004 = true := by
  dsimp only [t32004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60344_ok,t60345_ok,t60346_ok,t60347_ok,t60348_ok]
  decide +kernel
def t32003 : CertTree := (.branch false t60339 [(1,t60340),(4,t60341),(6,t60342),(8,t60343)])
theorem t32003_ok : checkTreeNode 12 85 9 [1,0,3,7,0,5,0,4,0,6,2] [] [] t32003 = true := by
  dsimp only [t32003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60339_ok,t60340_ok,t60341_ok,t60342_ok,t60343_ok]
  decide +kernel
def t32002 : CertTree := (.dual 16 [(3,p 0x1120e60e728d14830e1882),(1,p 0x39ce10840e1882)] [])
theorem t32002_ok : checkTreeNode 12 85 9 [1,0,3,0,6,5,0,4,8,7,2] [] [] t32002 = true := by
  decide +kernel
def t32001 : CertTree := (.dual 10004 [(556,p 0x5cb4a05a4e2d2616929120831a3082),(277,p 0x17292812938b14830e1882),(834,p 0xe1882)] [])
theorem t32001_ok : checkTreeNode 12 85 9 [1,0,3,0,6,5,8,4,0,7,2] [] [] t32001 = true := by
  decide +kernel
def t32000 : CertTree := (.conflictDup 2 4 4 6)
theorem t32000_ok : checkTreeNode 12 85 9 [1,0,3,8,6,5,0,4,0,7,2] [] [] t32000 = true := by
  decide +kernel
def t31999 : CertTree := (.conflictDup 0 2 9 11)
theorem t31999_ok : checkTreeNode 12 85 9 [1,8,3,0,6,5,0,4,0,7,2] [] [] t31999 = true := by
  decide +kernel
def t31998 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t31998_ok : checkTreeNode 12 85 9 [1,0,3,0,6,5,0,4,0,7,2] [8] [] t31998 = true := by
  decide +kernel
def t31997 : CertTree := (.conflictDup 0 3 9 11)
theorem t31997_ok : checkTreeNode 12 85 9 [1,6,3,0,0,5,0,4,0,8,2] [] [] t31997 = true := by
  decide +kernel
def t31996 : CertTree := (.advance 1 3 t60338)
theorem t31996_ok : checkTreeNode 12 85 9 [1,6,3,0,0,5,0,4,8,0,2] [] [] t31996 = true := by
  dsimp only [t31996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60338_ok]
  decide +kernel
def t31995 : CertTree := (.dual 2 [(1,p 0x174c94a06922106)] [])
theorem t31995_ok : checkTreeNode 12 85 9 [1,6,3,0,0,5,8,4,0,0,2] [] [] t31995 = true := by
  decide +kernel
def t31994 : CertTree := (.dual 10 [(1,p 0x175cb4a0992730839468c41852082902),(2,p 0x5c94a439ce)] [])
theorem t31994_ok : checkTreeNode 12 85 9 [1,6,3,0,8,5,0,4,0,0,2] [] [] t31994 = true := by
  decide +kernel
def t31993 : CertTree := (.dual 10000 [(238,p 0x175cb4a0990730f18a40c51862883142),(952,p 0x2eb92941120e61a2948),(477,p 0x2ea92941120e61a2948),(952,p 0x2ea9294111ce61a2948),(238,p 0x5c94a4294a)] [])
theorem t31993_ok : checkTreeNode 12 85 9 [1,6,3,8,0,5,0,4,0,0,2] [] [] t31993 = true := by
  decide +kernel
def t31992 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t31992_ok : checkTreeNode 12 85 9 [1,6,3,0,0,5,0,4,0,0,2] [8] [] t31992 = true := by
  decide +kernel
def t31991 : CertTree := (.branch false t60333 [(1,t60334),(3,t60335),(5,t60336),(8,t60337)])
theorem t31991_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,7,4,0,6,2] [] [] t31991 = true := by
  dsimp only [t31991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60333_ok,t60334_ok,t60335_ok,t60336_ok,t60337_ok]
  decide +kernel
def t31990 : CertTree := (.branch false t60328 [(1,t60329),(3,t60330),(6,t60331),(8,t60332)])
theorem t31990_ok : checkTreeNode 12 85 9 [1,0,3,0,5,7,0,4,0,6,2] [] [] t31990 = true := by
  dsimp only [t31990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60328_ok,t60329_ok,t60330_ok,t60331_ok,t60332_ok]
  decide +kernel
def t31989 : CertTree := (.conflictDup 7 9 9 11)
theorem t31989_ok : checkTreeNode 12 85 9 [1,0,3,0,5,7,0,4,6,8,2] [] [] t31989 = true := by
  decide +kernel
def t31988 : CertTree := (.conflictDup 4 6 6 8)
theorem t31988_ok : checkTreeNode 12 85 9 [1,0,3,0,5,7,8,4,6,0,2] [] [] t31988 = true := by
  decide +kernel
def t31987 : CertTree := (.dual 48 [(2,p 0x5cb5245a905c939841ca1ce4162882),(1,p 0x2e5a922d482641cc1ce5122082),(2,p 0x2e5a922d482241cc1ce5122082),(3,p 0xb96a4911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t31987_ok : checkTreeNode 12 85 9 [1,0,3,8,5,7,0,4,6,0,2] [] [] t31987 = true := by
  decide +kernel
def t31986 : CertTree := (.conflictDup 0 3 4 6)
theorem t31986_ok : checkTreeNode 12 85 9 [1,8,3,0,5,7,0,4,6,0,2] [] [] t31986 = true := by
  decide +kernel
def t31985 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t31985_ok : checkTreeNode 12 85 9 [1,0,3,0,5,7,0,4,6,0,2] [8] [] t31985 = true := by
  decide +kernel
def t31984 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t31984_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,6,4,8,7,2] [] [] t31984 = true := by
  decide +kernel
def t31983 : CertTree := (.dual 10004 [(556,p 0x5cb4a05a4e2d2616929120831a3082),(277,p 0x17292812938b14830e1882),(834,p 0xe1882)] [])
theorem t31983_ok : checkTreeNode 12 85 9 [1,0,3,0,5,8,6,4,0,7,2] [] [] t31983 = true := by
  decide +kernel
def t31982 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e448314318818c3162882),(1,p 0x5cb4a04a4e448314318818c3162882)] [])
theorem t31982_ok : checkTreeNode 12 85 9 [1,0,3,8,5,0,6,4,0,7,2] [] [] t31982 = true := by
  decide +kernel
def t31981 : CertTree := (.conflictDup 0 2 9 11)
theorem t31981_ok : checkTreeNode 12 85 9 [1,8,3,0,5,0,6,4,0,7,2] [] [] t31981 = true := by
  decide +kernel
def t31980 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t31980_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,6,4,0,7,2] [8] [] t31980 = true := by
  decide +kernel
def t31979 : CertTree := (.dual 16 [(3,p 0x1120e60e728d14830e1882),(1,p 0x39ce10840e1882)] [])
theorem t31979_ok : checkTreeNode 12 85 9 [1,0,3,0,5,6,0,4,8,7,2] [] [] t31979 = true := by
  decide +kernel
def t31978 : CertTree := (.dual 10005 [(667,p 0x5cb4a05a4e2d261692911c831a3082),(1666,p 0xa1082)] [])
theorem t31978_ok : checkTreeNode 12 85 9 [1,0,3,0,5,6,8,4,0,7,2] [] [] t31978 = true := by
  decide +kernel
def t31977 : CertTree := (.conflictDup 2 4 4 6)
theorem t31977_ok : checkTreeNode 12 85 9 [1,0,3,8,5,6,0,4,0,7,2] [] [] t31977 = true := by
  decide +kernel
def t31976 : CertTree := (.conflictDup 0 2 9 11)
theorem t31976_ok : checkTreeNode 12 85 9 [1,8,3,0,5,6,0,4,0,7,2] [] [] t31976 = true := by
  decide +kernel
def t31975 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t31975_ok : checkTreeNode 12 85 9 [1,0,3,0,5,6,0,4,0,7,2] [8] [] t31975 = true := by
  decide +kernel
def t31974 : CertTree := (.conflictDup 0 3 9 11)
theorem t31974_ok : checkTreeNode 12 85 9 [1,6,3,0,5,0,0,4,0,8,2] [] [] t31974 = true := by
  decide +kernel
def t31973 : CertTree := (.dual 10000 [(217,p 0x172d4916a4174c931468c41852082902),(870,p 0x172d4916a41344831468a41852082902),(217,p 0xb52879a318a),(1305,p 0x2d4a1e318c)] [])
theorem t31973_ok : checkTreeNode 12 85 9 [1,6,3,0,5,0,0,4,8,0,2] [] [] t31973 = true := by
  decide +kernel
def t31972 : CertTree := (.dual 10000 [(1111,p 0x175cb4a04a4e44831468a41852082902),(370,p 0x5d325281a318a),(1112,p 0x5c94a4318c),(370,p 0x5494a4318c)] [])
theorem t31972_ok : checkTreeNode 12 85 9 [1,6,3,0,5,0,8,4,0,0,2] [] [] t31972 = true := by
  decide +kernel
def t31971 : CertTree := (.dual 10 [(1,p 0x175cb4a0990730839468c41852082902),(1,p 0x174c94a041ce),(1,p 0x5c94a439ce)] [])
theorem t31971_ok : checkTreeNode 12 85 9 [1,6,3,0,5,8,0,4,0,0,2] [] [] t31971 = true := by
  decide +kernel
def t31970 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t31970_ok : checkTreeNode 12 85 9 [1,6,3,8,5,0,0,4,0,0,2] [] [] t31970 = true := by
  decide +kernel
def t31969 : CertTree := (.dual 48 [(2,p 0x2eb9694174c831478c41852082902),(1,p 0x2eb96941344731468a41842082102),(2,p 0x2eb96941144731468841842082102),(3,p 0xb9694913c63142908),(1,p 0x5a943c63182108)] [])
theorem t31969_ok : checkTreeNode 12 85 9 [1,6,3,0,5,0,0,4,0,0,2] [8] [] t31969 = true := by
  decide +kernel
def t16025 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t16025_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,5,4,7,6,2] [] [] t16025 = true := by
  decide +kernel
def t16024 : CertTree := (.dual 10001 [(189,p 0xb96940b49c5a4c4511c83162882),(660,p 0xb96940b49c4a4c44d1883122082),(1132,p 0x4a5234910830e1882)] [])
theorem t16024_ok : checkTreeNode 12 85 8 [1,0,3,0,0,7,5,4,0,6,2] [] [] t16024 = true := by
  decide +kernel
def t16023 : CertTree := (.advance 9 11 t32007)
theorem t16023_ok : checkTreeNode 12 85 8 [1,0,3,0,7,0,5,4,0,6,2] [] [] t16023 = true := by
  dsimp only [t16023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32007_ok]
  decide +kernel
def t16022 : CertTree := (.advance 9 11 t32006)
theorem t16022_ok : checkTreeNode 12 85 8 [1,0,3,7,0,0,5,4,0,6,2] [] [] t16022 = true := by
  dsimp only [t16022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32006_ok]
  decide +kernel
def t16021 : CertTree := (.conflictDup 0 2 9 11)
theorem t16021_ok : checkTreeNode 12 85 8 [1,7,3,0,0,0,5,4,0,6,2] [] [] t16021 = true := by
  decide +kernel
def t16020 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t16020_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,5,4,0,6,2] [7] [] t16020 = true := by
  decide +kernel
def t16019 : CertTree := (.conflictDup 6 8 9 11)
theorem t16019_ok : checkTreeNode 12 85 8 [1,0,3,0,6,0,5,4,0,7,2] [] [] t16019 = true := by
  decide +kernel
def t16018 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t16018_ok : checkTreeNode 12 85 8 [1,0,3,0,6,0,5,4,7,0,2] [] [] t16018 = true := by
  decide +kernel
def t16017 : CertTree := (.dual 10002 [(625,p 0x175cb4a05a4e2d2614929120831a3082),(938,p 0x1725290e1882)] [])
theorem t16017_ok : checkTreeNode 12 85 8 [1,0,3,0,6,7,5,4,0,0,2] [] [] t16017 = true := by
  decide +kernel
def t16016 : CertTree := (.dual 10002 [(531,p 0x175cb4a05a4e4c8314398818c3162882),(439,p 0x175cb4a04a4e447314398818c3162882),(151,p 0x5d729281a318a18c40a1082),(19,p 0x5d725281a318a18c40a1082),(15,p 0x5d525281a318a18c40a1082),(19,p 0x1729291a318a18c40a1082),(351,p 0x2e525218c60a1082),(215,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t16016_ok : checkTreeNode 12 85 8 [1,0,3,7,6,0,5,4,0,0,2] [] [] t16016 = true := by
  decide +kernel
def t16015 : CertTree := (.dual 11 [(1,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x5c94a4318c),(1,p 0x5294)] [])
theorem t16015_ok : checkTreeNode 12 85 8 [1,7,3,0,6,0,5,4,0,0,2] [] [] t16015 = true := by
  decide +kernel
def t16014 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t16014_ok : checkTreeNode 12 85 8 [1,0,3,0,6,0,5,4,0,0,2] [7] [] t16014 = true := by
  decide +kernel
def t16013 : CertTree := (.dual 10000 [(556,p 0x2641cc3cd1483122082),(555,p 0x2641cc3cd14830e1882),(1111,p 0x2239cc34b10830e1882)] [])
theorem t16013_ok : checkTreeNode 12 85 8 [1,0,3,0,0,5,0,4,7,6,2] [] [] t16013 = true := by
  decide +kernel
def t16012 : CertTree := (.advance 9 11 t32005)
theorem t16012_ok : checkTreeNode 12 85 8 [1,0,3,0,0,5,7,4,0,6,2] [] [] t16012 = true := by
  dsimp only [t16012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32005_ok]
  decide +kernel
def t16011 : CertTree := (.advance 9 11 t32004)
theorem t16011_ok : checkTreeNode 12 85 8 [1,0,3,0,7,5,0,4,0,6,2] [] [] t16011 = true := by
  dsimp only [t16011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32004_ok]
  decide +kernel
def t16010 : CertTree := (.advance 9 11 t32003)
theorem t16010_ok : checkTreeNode 12 85 8 [1,0,3,7,0,5,0,4,0,6,2] [] [] t16010 = true := by
  dsimp only [t16010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32003_ok]
  decide +kernel
def t16009 : CertTree := (.conflictDup 0 2 9 11)
theorem t16009_ok : checkTreeNode 12 85 8 [1,7,3,0,0,5,0,4,0,6,2] [] [] t16009 = true := by
  decide +kernel
def t16008 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t16008_ok : checkTreeNode 12 85 8 [1,0,3,0,0,5,0,4,0,6,2] [7] [] t16008 = true := by
  decide +kernel
def t16007 : CertTree := (.branch false t31998 [(1,t31999),(3,t32000),(6,t32001),(8,t32002)])
theorem t16007_ok : checkTreeNode 12 85 8 [1,0,3,0,6,5,0,4,0,7,2] [] [] t16007 = true := by
  dsimp only [t16007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31998_ok,t31999_ok,t32000_ok,t32001_ok,t32002_ok]
  decide +kernel
def t16006 : CertTree := (.conflictDup 4 6 7 9)
theorem t16006_ok : checkTreeNode 12 85 8 [1,0,3,0,6,5,0,4,7,0,2] [] [] t16006 = true := by
  decide +kernel
def t16005 : CertTree := (.conflictDup 4 6 6 8)
theorem t16005_ok : checkTreeNode 12 85 8 [1,0,3,0,6,5,7,4,0,0,2] [] [] t16005 = true := by
  decide +kernel
def t16004 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t16004_ok : checkTreeNode 12 85 8 [1,0,3,7,6,5,0,4,0,0,2] [] [] t16004 = true := by
  decide +kernel
def t16003 : CertTree := (.conflictDup 0 3 4 6)
theorem t16003_ok : checkTreeNode 12 85 8 [1,7,3,0,6,5,0,4,0,0,2] [] [] t16003 = true := by
  decide +kernel
def t16002 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t16002_ok : checkTreeNode 12 85 8 [1,0,3,0,6,5,0,4,0,0,2] [7] [] t16002 = true := by
  decide +kernel
def t16001 : CertTree := (.branch false t31992 [(3,t31993),(4,t31994),(6,t31995),(8,t31996),(9,t31997)])
theorem t16001_ok : checkTreeNode 12 85 8 [1,6,3,0,0,5,0,4,0,0,2] [] [] t16001 = true := by
  dsimp only [t16001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31992_ok,t31993_ok,t31994_ok,t31995_ok,t31996_ok,t31997_ok]
  decide +kernel
def t16000 : CertTree := (.dual 10000 [(833,p 0x2688e628d14830e1882),(1250,p 0x2278c628b14830e1882),(417,p 0x89e318a14840e1882)] [])
theorem t16000_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,0,4,7,6,2] [] [] t16000 = true := by
  decide +kernel
def t15999 : CertTree := (.advance 9 11 t31991)
theorem t15999_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,7,4,0,6,2] [] [] t15999 = true := by
  dsimp only [t15999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31991_ok]
  decide +kernel
def t15998 : CertTree := (.advance 9 11 t31990)
theorem t15998_ok : checkTreeNode 12 85 8 [1,0,3,0,5,7,0,4,0,6,2] [] [] t15998 = true := by
  dsimp only [t15998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31990_ok]
  decide +kernel
def t15997 : CertTree := (.dual 10001 [(156,p 0xb96941744831439881cc3162882),(313,p 0xb96941744731439881cc3162882),(312,p 0xb969415447314398818c3162882),(157,p 0xb969415447314318818c3162882),(156,p 0xb969413447314318818c3162882),(156,p 0xb9694113c7314318818c3162882)] [])
theorem t15997_ok : checkTreeNode 12 85 8 [1,0,3,7,5,0,0,4,0,6,2] [] [] t15997 = true := by
  decide +kernel
def t15996 : CertTree := (.conflictDup 0 2 9 11)
theorem t15996_ok : checkTreeNode 12 85 8 [1,7,3,0,5,0,0,4,0,6,2] [] [] t15996 = true := by
  decide +kernel
def t15995 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t15995_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,0,4,0,6,2] [7] [] t15995 = true := by
  decide +kernel
def t15994 : CertTree := (.dual 10000 [(833,p 0x2688e628d14830e1882),(1250,p 0x2278c628b14830e1882),(417,p 0x89e318a14840e1882)] [])
theorem t15994_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,0,4,6,7,2] [] [] t15994 = true := by
  decide +kernel
def t15993 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t15993_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,7,4,6,0,2] [] [] t15993 = true := by
  decide +kernel
def t15992 : CertTree := (.branch false t31985 [(1,t31986),(3,t31987),(6,t31988),(9,t31989)])
theorem t15992_ok : checkTreeNode 12 85 8 [1,0,3,0,5,7,0,4,6,0,2] [] [] t15992 = true := by
  dsimp only [t15992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31985_ok,t31986_ok,t31987_ok,t31988_ok,t31989_ok]
  decide +kernel
def t15991 : CertTree := (.conflictDup 2 4 7 9)
theorem t15991_ok : checkTreeNode 12 85 8 [1,0,3,7,5,0,0,4,6,0,2] [] [] t15991 = true := by
  decide +kernel
def t15990 : CertTree := (.conflictDup 1 3 7 9)
theorem t15990_ok : checkTreeNode 12 85 8 [1,7,3,0,5,0,0,4,6,0,2] [] [] t15990 = true := by
  decide +kernel
def t15989 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f1883162882),(1,p 0x2e5a922d482688e628d1483122082),(2,p 0x2e5a922d482288e628d1083122082),(3,p 0x5cb52489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t15989_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,0,4,6,0,2] [7] [] t15989 = true := by
  decide +kernel
def t15988 : CertTree := (.branch false t31980 [(1,t31981),(3,t31982),(5,t31983),(8,t31984)])
theorem t15988_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,6,4,0,7,2] [] [] t15988 = true := by
  dsimp only [t15988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31980_ok,t31981_ok,t31982_ok,t31983_ok,t31984_ok]
  decide +kernel
def t15987 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t15987_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,6,4,7,0,2] [] [] t15987 = true := by
  decide +kernel
def t15986 : CertTree := (.dual 10002 [(625,p 0x175cb4a05a4e2d2614929120831a3082),(938,p 0x1725290e1882)] [])
theorem t15986_ok : checkTreeNode 12 85 8 [1,0,3,0,5,7,6,4,0,0,2] [] [] t15986 = true := by
  decide +kernel
def t15985 : CertTree := (.conflictDup 2 4 6 8)
theorem t15985_ok : checkTreeNode 12 85 8 [1,0,3,7,5,0,6,4,0,0,2] [] [] t15985 = true := by
  decide +kernel
def t15984 : CertTree := (.conflictDup 1 3 6 8)
theorem t15984_ok : checkTreeNode 12 85 8 [1,7,3,0,5,0,6,4,0,0,2] [] [] t15984 = true := by
  decide +kernel
def t15983 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t15983_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,6,4,0,0,2] [7] [] t15983 = true := by
  decide +kernel
def t15982 : CertTree := (.branch false t31975 [(1,t31976),(3,t31977),(6,t31978),(8,t31979)])
theorem t15982_ok : checkTreeNode 12 85 8 [1,0,3,0,5,6,0,4,0,7,2] [] [] t15982 = true := by
  dsimp only [t15982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31975_ok,t31976_ok,t31977_ok,t31978_ok,t31979_ok]
  decide +kernel
def t15981 : CertTree := (.conflictDup 4 6 7 9)
theorem t15981_ok : checkTreeNode 12 85 8 [1,0,3,0,5,6,0,4,7,0,2] [] [] t15981 = true := by
  decide +kernel
def t15980 : CertTree := (.conflictDup 4 6 6 8)
theorem t15980_ok : checkTreeNode 12 85 8 [1,0,3,0,5,6,7,4,0,0,2] [] [] t15980 = true := by
  decide +kernel
def t15979 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t15979_ok : checkTreeNode 12 85 8 [1,0,3,7,5,6,0,4,0,0,2] [] [] t15979 = true := by
  decide +kernel
def t15978 : CertTree := (.conflictDup 0 3 4 6)
theorem t15978_ok : checkTreeNode 12 85 8 [1,7,3,0,5,6,0,4,0,0,2] [] [] t15978 = true := by
  decide +kernel
def t15977 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t15977_ok : checkTreeNode 12 85 8 [1,0,3,0,5,6,0,4,0,0,2] [7] [] t15977 = true := by
  decide +kernel
def t15976 : CertTree := (.branch false t31969 [(3,t31970),(5,t31971),(6,t31972),(8,t31973),(9,t31974)])
theorem t15976_ok : checkTreeNode 12 85 8 [1,6,3,0,5,0,0,4,0,0,2] [] [] t15976 = true := by
  dsimp only [t15976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31969_ok,t31970_ok,t31971_ok,t31972_ok,t31973_ok,t31974_ok]
  decide +kernel
def t7396 : CertTree := (.branch false t16020 [(1,t16021),(3,t16022),(4,t16023),(5,t16024),(8,t16025)])
theorem t7396_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,5,4,0,6,2] [] [] t7396 = true := by
  dsimp only [t7396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16020_ok,t16021_ok,t16022_ok,t16023_ok,t16024_ok,t16025_ok]
  decide +kernel
def t7395 : CertTree := (.dual 9998 [(526,p 0x2e5a922d4816a39344f1883162882),(181,p 0x2e5a922d4816a39344b1483162882),(115,p 0x2e5a922d4816a39344b1483122082),(181,p 0x2e5a922d4816a39144b1483122082),(148,p 0x16a5112c910830e1882),(148,p 0x5a9444b10840e1882),(543,p 0x5a9434b10840a1082),(148,p 0x16a50d14a50a1082)] [])
theorem t7395_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,5,4,6,0,2] [] [] t7395 = true := by
  decide +kernel
def t7394 : CertTree := (.dual 10000 [(273,p 0x2eb96940b49c5a4c4512083162882),(454,p 0x2eb96940b49c5a4c44d1883122082),(1273,p 0x2e4a5234910830e1882)] [])
theorem t7394_ok : checkTreeNode 12 85 7 [1,0,3,0,0,6,5,4,0,0,2] [] [] t7394 = true := by
  decide +kernel
def t7393 : CertTree := (.branch false t16014 [(1,t16015),(3,t16016),(5,t16017),(8,t16018),(9,t16019)])
theorem t7393_ok : checkTreeNode 12 85 7 [1,0,3,0,6,0,5,4,0,0,2] [] [] t7393 = true := by
  dsimp only [t7393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16014_ok,t16015_ok,t16016_ok,t16017_ok,t16018_ok,t16019_ok]
  decide +kernel
def t7392 : CertTree := (.conflictDup 2 4 6 8)
theorem t7392_ok : checkTreeNode 12 85 7 [1,0,3,6,0,0,5,4,0,0,2] [] [] t7392 = true := by
  decide +kernel
def t7391 : CertTree := (.conflictDup 1 3 6 8)
theorem t7391_ok : checkTreeNode 12 85 7 [1,6,3,0,0,0,5,4,0,0,2] [] [] t7391 = true := by
  decide +kernel
def t7390 : CertTree := (.dual 48 [(2,p 0x5d72d2816939344f1883162882),(1,p 0x5d72d281293913cd1483122082),(2,p 0x2eb9694113cd1083122082),(3,p 0x2e5a523cd14840e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t7390_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,5,4,0,0,2] [6] [] t7390 = true := by
  decide +kernel
def t7389 : CertTree := (.branch false t16008 [(1,t16009),(3,t16010),(4,t16011),(6,t16012),(8,t16013)])
theorem t7389_ok : checkTreeNode 12 85 7 [1,0,3,0,0,5,0,4,0,6,2] [] [] t7389 = true := by
  dsimp only [t7389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16008_ok,t16009_ok,t16010_ok,t16011_ok,t16012_ok,t16013_ok]
  decide +kernel
def t7388 : CertTree := (.dual 10001 [(429,p 0x2e5a922d482649cc44d1883122082),(285,p 0x2e5a922d482649cc44d1483122082),(572,p 0x2e5a922d482641cc3cd1483122082),(285,p 0x2e5a922d482239cc34910830e1882),(286,p 0x5a9418a50e1882)] [])
theorem t7388_ok : checkTreeNode 12 85 7 [1,0,3,0,0,5,0,4,6,0,2] [] [] t7388 = true := by
  decide +kernel
def t7387 : CertTree := (.dual 10000 [(273,p 0x2eb96940b49c5a4c4512083162882),(454,p 0x2eb96940b49c5a4c44d1883122082),(1273,p 0x2e4a5234910830e1882)] [])
theorem t7387_ok : checkTreeNode 12 85 7 [1,0,3,0,0,5,6,4,0,0,2] [] [] t7387 = true := by
  decide +kernel
def t7386 : CertTree := (.branch false t16002 [(1,t16003),(3,t16004),(6,t16005),(8,t16006),(9,t16007)])
theorem t7386_ok : checkTreeNode 12 85 7 [1,0,3,0,6,5,0,4,0,0,2] [] [] t7386 = true := by
  dsimp only [t7386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16002_ok,t16003_ok,t16004_ok,t16005_ok,t16006_ok,t16007_ok]
  decide +kernel
def t7385 : CertTree := (.dual 10005 [(31,p 0x2eb9694172ce622414820a31a3082),(1227,p 0x2eb96941320e61e314818a3122082),(184,p 0x2eb92941120e61a314814a3122082),(306,p 0xb9294911ce60e1882),(491,p 0xb52839ce)] [])
theorem t7385_ok : checkTreeNode 12 85 7 [1,0,3,6,0,5,0,4,0,0,2] [] [] t7385 = true := by
  decide +kernel
def t7384 : CertTree := (.advance 0 2 t16001)
theorem t7384_ok : checkTreeNode 12 85 7 [1,6,3,0,0,5,0,4,0,0,2] [] [] t7384 = true := by
  dsimp only [t7384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16001_ok]
  decide +kernel
def t7383 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f1883162882),(1,p 0x5d72d282641cc3cd1483122082),(2,p 0x5d72d282241cc3cd1083122082),(3,p 0x5cb4a488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t7383_ok : checkTreeNode 12 85 7 [1,0,3,0,0,5,0,4,0,0,2] [6] [] t7383 = true := by
  decide +kernel
def t7382 : CertTree := (.branch false t15995 [(1,t15996),(3,t15997),(5,t15998),(6,t15999),(8,t16000)])
theorem t7382_ok : checkTreeNode 12 85 7 [1,0,3,0,5,0,0,4,0,6,2] [] [] t7382 = true := by
  dsimp only [t7382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15995_ok,t15996_ok,t15997_ok,t15998_ok,t15999_ok,t16000_ok]
  decide +kernel
def t7381 : CertTree := (.branch false t15989 [(1,t15990),(3,t15991),(5,t15992),(6,t15993),(9,t15994)])
theorem t7381_ok : checkTreeNode 12 85 7 [1,0,3,0,5,0,0,4,6,0,2] [] [] t7381 = true := by
  dsimp only [t7381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15989_ok,t15990_ok,t15991_ok,t15992_ok,t15993_ok,t15994_ok]
  decide +kernel
def t7380 : CertTree := (.branch false t15983 [(1,t15984),(3,t15985),(5,t15986),(8,t15987),(9,t15988)])
theorem t7380_ok : checkTreeNode 12 85 7 [1,0,3,0,5,0,6,4,0,0,2] [] [] t7380 = true := by
  dsimp only [t7380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15983_ok,t15984_ok,t15985_ok,t15986_ok,t15987_ok,t15988_ok]
  decide +kernel
def t7379 : CertTree := (.branch false t15977 [(1,t15978),(3,t15979),(6,t15980),(8,t15981),(9,t15982)])
theorem t7379_ok : checkTreeNode 12 85 7 [1,0,3,0,5,6,0,4,0,0,2] [] [] t7379 = true := by
  dsimp only [t7379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15977_ok,t15978_ok,t15979_ok,t15980_ok,t15981_ok,t15982_ok]
  decide +kernel
def t7378 : CertTree := (.dual 9998 [(333,p 0x2eb9694174c8314398818c3162882),(667,p 0x175cb4a09a2398a18c4122082),(333,p 0x175cb4a08a2398a18c4122082),(667,p 0x16a50f18c60a1082)] [])
theorem t7378_ok : checkTreeNode 12 85 7 [1,0,3,6,5,0,0,4,0,0,2] [] [] t7378 = true := by
  decide +kernel
def t7377 : CertTree := (.advance 0 2 t15976)
theorem t7377_ok : checkTreeNode 12 85 7 [1,6,3,0,5,0,0,4,0,0,2] [] [] t7377 = true := by
  dsimp only [t7377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15976_ok]
  decide +kernel
def t7376 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f1883162882),(1,p 0x5d72d282688e628d1483122082),(2,p 0x5d72d282288e628d1083122082),(3,p 0x5cb4a489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t7376_ok : checkTreeNode 12 85 7 [1,0,3,0,5,0,0,4,0,0,2] [6] [] t7376 = true := by
  decide +kernel
def t2878 : CertTree := (.dual 10000 [(214,p 0x5cb5245a905d34cd1883162882),(215,p 0x5cb5245a904d344d1483122082),(785,p 0x5cb5245a904d13cd1483122082),(286,p 0x5cb5245a904cf34b10830e1882),(36,p 0x5a9444d18a50e1882),(250,p 0x16a50d18a50e1882)] [])
theorem t2878_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,0,4,5,0,2] [] [] t2878 = true := by
  decide +kernel
def t2877 : CertTree := (.branch false t7390 [(1,t7391),(3,t7392),(4,t7393),(5,t7394),(8,t7395),(9,t7396)])
theorem t2877_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,5,4,0,0,2] [] [] t2877 = true := by
  dsimp only [t2877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7390_ok,t7391_ok,t7392_ok,t7393_ok,t7394_ok,t7395_ok,t7396_ok]
  decide +kernel
def t2876 : CertTree := (.branch false t7383 [(1,t7384),(3,t7385),(4,t7386),(6,t7387),(8,t7388),(9,t7389)])
theorem t2876_ok : checkTreeNode 12 85 6 [1,0,3,0,0,5,0,4,0,0,2] [] [] t2876 = true := by
  dsimp only [t2876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7383_ok,t7384_ok,t7385_ok,t7386_ok,t7387_ok,t7388_ok,t7389_ok]
  decide +kernel
def t2875 : CertTree := (.branch false t7376 [(1,t7377),(3,t7378),(5,t7379),(6,t7380),(8,t7381),(9,t7382)])
theorem t2875_ok : checkTreeNode 12 85 6 [1,0,3,0,5,0,0,4,0,0,2] [] [] t2875 = true := by
  dsimp only [t2875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7376_ok,t7377_ok,t7378_ok,t7379_ok,t7380_ok,t7381_ok,t7382_ok]
  decide +kernel
end Pure12L85
