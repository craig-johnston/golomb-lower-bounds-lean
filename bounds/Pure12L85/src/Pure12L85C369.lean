import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211073 : CertTree := (.conflictDup 3 6 7 11)
theorem t211073_ok : checkTreeNode 12 85 18 [1,15,4,10,13,5,7,17,3,6,2] [] [] t211073 = true := by
  decide +kernel
def t211072 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t211072_ok : checkTreeNode 12 85 18 [1,15,4,10,13,5,7,0,3,6,2] [17] [] t211072 = true := by
  decide +kernel
def t210730 : CertTree := (.branch false t211072 [(7,t211073)])
theorem t210730_ok : checkTreeNode 12 85 17 [1,15,4,10,13,5,7,0,3,6,2] [] [] t210730 = true := by
  dsimp only [t210730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211072_ok,t211073_ok]
  decide +kernel
def t210729 : CertTree := (.dual 9998 [(714,p 0x68c41842082102),(2143,p 0x122106)] [])
theorem t210729_ok : checkTreeNode 12 85 17 [1,6,4,0,9,5,8,12,3,16,2] [] [] t210729 = true := by
  decide +kernel
def t210728 : CertTree := (.conflictDup 2 4 6 8)
theorem t210728_ok : checkTreeNode 12 85 17 [1,6,4,16,9,5,8,12,3,0,2] [] [] t210728 = true := by
  decide +kernel
def t210727 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t210727_ok : checkTreeNode 12 85 17 [1,6,4,0,9,5,8,12,3,0,2] [16] [] t210727 = true := by
  decide +kernel
def t210726 : CertTree := (.conflictDup 6 8 8 11)
theorem t210726_ok : checkTreeNode 12 85 17 [1,6,4,0,8,5,9,12,3,16,2] [] [] t210726 = true := by
  decide +kernel
def t210725 : CertTree := (.conflictDup 3 5 6 9)
theorem t210725_ok : checkTreeNode 12 85 17 [1,6,4,16,8,5,9,12,3,0,2] [] [] t210725 = true := by
  decide +kernel
def t210724 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t210724_ok : checkTreeNode 12 85 17 [1,6,4,0,8,5,9,12,3,0,2] [16] [] t210724 = true := by
  decide +kernel
def t209724 : CertTree := (.conflictDup 4 6 7 9)
theorem t209724_ok : checkTreeNode 12 85 16 [1,0,4,10,13,5,7,15,3,6,2] [] [] t209724 = true := by
  decide +kernel
def t209723 : CertTree := (.advance 0 2 t210730)
theorem t209723_ok : checkTreeNode 12 85 16 [1,15,4,10,13,5,7,0,3,6,2] [] [] t209723 = true := by
  dsimp only [t209723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210730_ok]
  decide +kernel
def t209722 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t209722_ok : checkTreeNode 12 85 16 [1,0,4,10,13,5,7,0,3,6,2] [15] [] t209722 = true := by
  decide +kernel
def t209721 : CertTree := (.branch false t210727 [(3,t210728),(9,t210729)])
theorem t209721_ok : checkTreeNode 12 85 16 [1,6,4,0,9,5,8,12,3,0,2] [] [] t209721 = true := by
  dsimp only [t209721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210727_ok,t210728_ok,t210729_ok]
  decide +kernel
def t209720 : CertTree := (.conflictDup 4 7 7 10)
theorem t209720_ok : checkTreeNode 12 85 16 [1,6,4,0,8,5,14,9,3,15,2] [] [] t209720 = true := by
  decide +kernel
def t209719 : CertTree := (.conflictDup 0 4 6 9)
theorem t209719_ok : checkTreeNode 12 85 16 [1,6,4,15,8,5,14,9,3,0,2] [] [] t209719 = true := by
  decide +kernel
def t209718 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t209718_ok : checkTreeNode 12 85 16 [1,6,4,0,8,5,14,9,3,0,2] [15] [] t209718 = true := by
  decide +kernel
def t209717 : CertTree := (.branch false t210724 [(3,t210725),(9,t210726)])
theorem t209717_ok : checkTreeNode 12 85 16 [1,6,4,0,8,5,9,12,3,0,2] [] [] t209717 = true := by
  dsimp only [t209717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210724_ok,t210725_ok,t210726_ok]
  decide +kernel
def t206244 : CertTree := (.conflictDup 3 5 7 10)
theorem t206244_ok : checkTreeNode 12 85 15 [1,0,4,13,10,5,7,14,3,6,2] [] [] t206244 = true := by
  decide +kernel
def t206243 : CertTree := (.conflictDup 0 2 4 6)
theorem t206243_ok : checkTreeNode 12 85 15 [1,14,4,13,10,5,7,0,3,6,2] [] [] t206243 = true := by
  decide +kernel
def t206242 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t206242_ok : checkTreeNode 12 85 15 [1,0,4,13,10,5,7,0,3,6,2] [14] [] t206242 = true := by
  decide +kernel
def t206241 : CertTree := (.branch false t209722 [(1,t209723),(7,t209724)])
theorem t206241_ok : checkTreeNode 12 85 15 [1,0,4,10,13,5,7,0,3,6,2] [] [] t206241 = true := by
  dsimp only [t206241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209722_ok,t209723_ok,t209724_ok]
  decide +kernel
def t206240 : CertTree := (.conflictDup 3 6 7 11)
theorem t206240_ok : checkTreeNode 12 85 15 [1,0,4,13,7,5,10,14,3,6,2] [] [] t206240 = true := by
  decide +kernel
def t206239 : CertTree := (.conflictDup 0 2 5 7)
theorem t206239_ok : checkTreeNode 12 85 15 [1,14,4,13,7,5,10,0,3,6,2] [] [] t206239 = true := by
  decide +kernel
def t206238 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t206238_ok : checkTreeNode 12 85 15 [1,0,4,13,7,5,10,0,3,6,2] [14] [] t206238 = true := by
  decide +kernel
def t206237 : CertTree := (.advance 7 9 t209721)
theorem t206237_ok : checkTreeNode 12 85 15 [1,6,4,0,9,5,8,12,3,0,2] [] [] t206237 = true := by
  dsimp only [t206237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209721_ok]
  decide +kernel
def t206236 : CertTree := (.dual 2 [(1,p 0xf1ce6122106)] [])
theorem t206236_ok : checkTreeNode 12 85 15 [1,6,4,0,8,5,0,9,3,14,2] [] [] t206236 = true := by
  decide +kernel
def t206235 : CertTree := (.branch false t209718 [(3,t209719),(9,t209720)])
theorem t206235_ok : checkTreeNode 12 85 15 [1,6,4,0,8,5,14,9,3,0,2] [] [] t206235 = true := by
  dsimp only [t206235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209718_ok,t209719_ok,t209720_ok]
  decide +kernel
def t206234 : CertTree := (.dual 7 [(1,p 0x5cb5245a904c939839ca)] [])
theorem t206234_ok : checkTreeNode 12 85 15 [1,6,4,14,8,5,0,9,3,0,2] [] [] t206234 = true := by
  decide +kernel
def t206233 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t206233_ok : checkTreeNode 12 85 15 [1,6,4,0,8,5,0,9,3,0,2] [14] [] t206233 = true := by
  decide +kernel
def t206232 : CertTree := (.advance 7 9 t209717)
theorem t206232_ok : checkTreeNode 12 85 15 [1,6,4,0,8,5,9,12,3,0,2] [] [] t206232 = true := by
  dsimp only [t206232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209717_ok]
  decide +kernel
def t206231 : CertTree := (.conflictDup 5 7 8 10)
theorem t206231_ok : checkTreeNode 12 85 15 [1,6,4,0,5,8,9,12,3,14,2] [] [] t206231 = true := by
  decide +kernel
def t206230 : CertTree := (.conflictDup 1 4 6 9)
theorem t206230_ok : checkTreeNode 12 85 15 [1,6,4,14,5,8,9,12,3,0,2] [] [] t206230 = true := by
  decide +kernel
def t206229 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t206229_ok : checkTreeNode 12 85 15 [1,6,4,0,5,8,9,12,3,0,2] [14] [] t206229 = true := by
  decide +kernel
def t196805 : CertTree := (.conflictDup 4 7 7 10)
theorem t196805_ok : checkTreeNode 12 85 14 [1,0,4,0,10,5,7,13,3,6,2] [] [] t196805 = true := by
  decide +kernel
def t196804 : CertTree := (.branch false t206242 [(1,t206243),(7,t206244)])
theorem t196804_ok : checkTreeNode 12 85 14 [1,0,4,13,10,5,7,0,3,6,2] [] [] t196804 = true := by
  dsimp only [t196804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206242_ok,t206243_ok,t206244_ok]
  decide +kernel
def t196803 : CertTree := (.dual 2 [(1,p 0x2508122106)] [])
theorem t196803_ok : checkTreeNode 12 85 14 [1,13,4,0,10,5,7,0,3,6,2] [] [] t196803 = true := by
  decide +kernel
def t196802 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t196802_ok : checkTreeNode 12 85 14 [1,0,4,0,10,5,7,0,3,6,2] [13] [] t196802 = true := by
  decide +kernel
def t196801 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t196801_ok : checkTreeNode 12 85 14 [1,0,4,10,0,5,7,13,3,6,2] [] [] t196801 = true := by
  decide +kernel
def t196800 : CertTree := (.advance 2 4 t206241)
theorem t196800_ok : checkTreeNode 12 85 14 [1,0,4,10,13,5,7,0,3,6,2] [] [] t196800 = true := by
  dsimp only [t196800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206241_ok]
  decide +kernel
def t196799 : CertTree := (.conflictDup 0 2 2 4)
theorem t196799_ok : checkTreeNode 12 85 14 [1,13,4,10,0,5,7,0,3,6,2] [] [] t196799 = true := by
  decide +kernel
def t196798 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t196798_ok : checkTreeNode 12 85 14 [1,0,4,10,0,5,7,0,3,6,2] [13] [] t196798 = true := by
  decide +kernel
def t196797 : CertTree := (.conflictDup 4 7 7 10)
theorem t196797_ok : checkTreeNode 12 85 14 [1,0,4,0,7,5,10,13,3,6,2] [] [] t196797 = true := by
  decide +kernel
def t196796 : CertTree := (.branch false t206238 [(1,t206239),(7,t206240)])
theorem t196796_ok : checkTreeNode 12 85 14 [1,0,4,13,7,5,10,0,3,6,2] [] [] t196796 = true := by
  dsimp only [t196796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206238_ok,t206239_ok,t206240_ok]
  decide +kernel
def t196795 : CertTree := (.dual 2 [(1,p 0x2508122106)] [])
theorem t196795_ok : checkTreeNode 12 85 14 [1,13,4,0,7,5,10,0,3,6,2] [] [] t196795 = true := by
  decide +kernel
def t196794 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t196794_ok : checkTreeNode 12 85 14 [1,0,4,0,7,5,10,0,3,6,2] [13] [] t196794 = true := by
  decide +kernel
def t196793 : CertTree := (.advance 4 6 t206237)
theorem t196793_ok : checkTreeNode 12 85 14 [1,6,4,0,9,5,8,12,3,0,2] [] [] t196793 = true := by
  dsimp only [t196793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206237_ok]
  decide +kernel
def t196792 : CertTree := (.branch false t206233 [(3,t206234),(6,t206235),(9,t206236)])
theorem t196792_ok : checkTreeNode 12 85 14 [1,6,4,0,8,5,0,9,3,0,2] [] [] t196792 = true := by
  dsimp only [t196792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206233_ok,t206234_ok,t206235_ok,t206236_ok]
  decide +kernel
def t196791 : CertTree := (.advance 5 7 t206232)
theorem t196791_ok : checkTreeNode 12 85 14 [1,6,4,0,8,5,9,12,3,0,2] [] [] t196791 = true := by
  dsimp only [t196791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206232_ok]
  decide +kernel
def t196790 : CertTree := (.conflictDup 7 9 9 11)
theorem t196790_ok : checkTreeNode 12 85 14 [1,6,4,0,5,9,8,12,3,13,2] [] [] t196790 = true := by
  decide +kernel
def t196789 : CertTree := (.conflictDup 1 4 6 9)
theorem t196789_ok : checkTreeNode 12 85 14 [1,6,4,13,5,9,8,12,3,0,2] [] [] t196789 = true := by
  decide +kernel
def t196788 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t196788_ok : checkTreeNode 12 85 14 [1,6,4,0,5,9,8,12,3,0,2] [13] [] t196788 = true := by
  decide +kernel
def t196787 : CertTree := (.branch false t206229 [(3,t206230),(9,t206231)])
theorem t196787_ok : checkTreeNode 12 85 14 [1,6,4,0,5,8,9,12,3,0,2] [] [] t196787 = true := by
  dsimp only [t196787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206229_ok,t206230_ok,t206231_ok]
  decide +kernel
def t176769 : CertTree := (.branch false t196802 [(1,t196803),(3,t196804),(7,t196805)])
theorem t176769_ok : checkTreeNode 12 85 13 [1,0,4,0,10,5,7,0,3,6,2] [] [] t176769 = true := by
  dsimp only [t176769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196802_ok,t196803_ok,t196804_ok,t196805_ok]
  decide +kernel
def t176768 : CertTree := (.branch false t196798 [(1,t196799),(4,t196800),(7,t196801)])
theorem t176768_ok : checkTreeNode 12 85 13 [1,0,4,10,0,5,7,0,3,6,2] [] [] t176768 = true := by
  dsimp only [t176768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196798_ok,t196799_ok,t196800_ok,t196801_ok]
  decide +kernel
def t176767 : CertTree := (.branch false t196794 [(1,t196795),(3,t196796),(7,t196797)])
theorem t176767_ok : checkTreeNode 12 85 13 [1,0,4,0,7,5,10,0,3,6,2] [] [] t176767 = true := by
  dsimp only [t176767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196794_ok,t196795_ok,t196796_ok,t196797_ok]
  decide +kernel
def t176766 : CertTree := (.conflictDup 4 6 9 11)
theorem t176766_ok : checkTreeNode 12 85 13 [1,6,4,0,9,5,8,0,3,12,2] [] [] t176766 = true := by
  decide +kernel
def t176765 : CertTree := (.advance 5 7 t196793)
theorem t176765_ok : checkTreeNode 12 85 13 [1,6,4,0,9,5,8,12,3,0,2] [] [] t176765 = true := by
  dsimp only [t176765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196793_ok]
  decide +kernel
def t176764 : CertTree := (.conflictDup 1 4 4 7)
theorem t176764_ok : checkTreeNode 12 85 13 [1,6,4,12,9,5,8,0,3,0,2] [] [] t176764 = true := by
  decide +kernel
def t176763 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t176763_ok : checkTreeNode 12 85 13 [1,6,4,0,9,5,8,0,3,0,2] [12] [] t176763 = true := by
  decide +kernel
def t176762 : CertTree := (.advance 4 6 t196792)
theorem t176762_ok : checkTreeNode 12 85 13 [1,6,4,0,8,5,0,9,3,0,2] [] [] t176762 = true := by
  dsimp only [t176762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196792_ok]
  decide +kernel
def t176761 : CertTree := (.conflictDup 5 7 9 11)
theorem t176761_ok : checkTreeNode 12 85 13 [1,6,4,0,8,5,9,0,3,12,2] [] [] t176761 = true := by
  decide +kernel
def t176760 : CertTree := (.advance 4 6 t196791)
theorem t176760_ok : checkTreeNode 12 85 13 [1,6,4,0,8,5,9,12,3,0,2] [] [] t176760 = true := by
  dsimp only [t176760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196791_ok]
  decide +kernel
def t176759 : CertTree := (.conflictDup 1 4 4 7)
theorem t176759_ok : checkTreeNode 12 85 13 [1,6,4,12,8,5,9,0,3,0,2] [] [] t176759 = true := by
  decide +kernel
def t176758 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t176758_ok : checkTreeNode 12 85 13 [1,6,4,0,8,5,9,0,3,0,2] [12] [] t176758 = true := by
  decide +kernel
def t176757 : CertTree := (.conflictDup 4 6 7 9)
theorem t176757_ok : checkTreeNode 12 85 13 [1,0,4,0,5,10,7,12,3,6,2] [] [] t176757 = true := by
  decide +kernel
def t176756 : CertTree := (.conflictDup 3 5 5 7)
theorem t176756_ok : checkTreeNode 12 85 13 [1,0,4,12,5,10,7,0,3,6,2] [] [] t176756 = true := by
  decide +kernel
def t176755 : CertTree := (.conflictDup 0 3 5 7)
theorem t176755_ok : checkTreeNode 12 85 13 [1,12,4,0,5,10,7,0,3,6,2] [] [] t176755 = true := by
  decide +kernel
def t176754 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t176754_ok : checkTreeNode 12 85 13 [1,0,4,0,5,10,7,0,3,6,2] [12] [] t176754 = true := by
  decide +kernel
def t176753 : CertTree := (.conflictDup 4 6 9 11)
theorem t176753_ok : checkTreeNode 12 85 13 [1,6,4,0,5,9,8,0,3,12,2] [] [] t176753 = true := by
  decide +kernel
def t176752 : CertTree := (.branch false t196788 [(3,t196789),(9,t196790)])
theorem t176752_ok : checkTreeNode 12 85 13 [1,6,4,0,5,9,8,12,3,0,2] [] [] t176752 = true := by
  dsimp only [t176752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196788_ok,t196789_ok,t196790_ok]
  decide +kernel
def t176751 : CertTree := (.conflictDup 3 5 5 7)
theorem t176751_ok : checkTreeNode 12 85 13 [1,6,4,12,5,9,8,0,3,0,2] [] [] t176751 = true := by
  decide +kernel
def t176750 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t176750_ok : checkTreeNode 12 85 13 [1,6,4,0,5,9,8,0,3,0,2] [12] [] t176750 = true := by
  decide +kernel
def t176749 : CertTree := (.conflictDup 5 7 8 11)
theorem t176749_ok : checkTreeNode 12 85 13 [1,6,4,0,5,8,9,0,3,12,2] [] [] t176749 = true := by
  decide +kernel
def t176748 : CertTree := (.advance 4 6 t196787)
theorem t176748_ok : checkTreeNode 12 85 13 [1,6,4,0,5,8,9,12,3,0,2] [] [] t176748 = true := by
  dsimp only [t176748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196787_ok]
  decide +kernel
def t176747 : CertTree := (.conflictDup 3 5 5 7)
theorem t176747_ok : checkTreeNode 12 85 13 [1,6,4,12,5,8,9,0,3,0,2] [] [] t176747 = true := by
  decide +kernel
def t176746 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t176746_ok : checkTreeNode 12 85 13 [1,6,4,0,5,8,9,0,3,0,2] [12] [] t176746 = true := by
  decide +kernel
def t143529 : CertTree := (.advance 5 7 t176769)
theorem t143529_ok : checkTreeNode 12 85 12 [1,0,4,0,10,5,7,0,3,6,2] [] [] t143529 = true := by
  dsimp only [t143529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176769_ok]
  decide +kernel
def t143528 : CertTree := (.advance 5 7 t176768)
theorem t143528_ok : checkTreeNode 12 85 12 [1,0,4,10,0,5,7,0,3,6,2] [] [] t143528 = true := by
  dsimp only [t143528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176768_ok]
  decide +kernel
def t143527 : CertTree := (.advance 4 6 t176767)
theorem t143527_ok : checkTreeNode 12 85 12 [1,0,4,0,7,5,10,0,3,6,2] [] [] t143527 = true := by
  dsimp only [t143527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176767_ok]
  decide +kernel
def t143526 : CertTree := (.branch false t176763 [(3,t176764),(7,t176765),(9,t176766)])
theorem t143526_ok : checkTreeNode 12 85 12 [1,6,4,0,9,5,8,0,3,0,2] [] [] t143526 = true := by
  dsimp only [t143526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176763_ok,t176764_ok,t176765_ok,t176766_ok]
  decide +kernel
def t143525 : CertTree := (.advance 7 9 t176762)
theorem t143525_ok : checkTreeNode 12 85 12 [1,6,4,0,8,5,0,9,3,0,2] [] [] t143525 = true := by
  dsimp only [t143525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176762_ok]
  decide +kernel
def t143524 : CertTree := (.branch false t176758 [(3,t176759),(7,t176760),(9,t176761)])
theorem t143524_ok : checkTreeNode 12 85 12 [1,6,4,0,8,5,9,0,3,0,2] [] [] t143524 = true := by
  dsimp only [t143524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176758_ok,t176759_ok,t176760_ok,t176761_ok]
  decide +kernel
def t143523 : CertTree := (.branch false t176754 [(1,t176755),(3,t176756),(7,t176757)])
theorem t143523_ok : checkTreeNode 12 85 12 [1,0,4,0,5,10,7,0,3,6,2] [] [] t143523 = true := by
  dsimp only [t143523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176754_ok,t176755_ok,t176756_ok,t176757_ok]
  decide +kernel
def t143522 : CertTree := (.branch false t176750 [(3,t176751),(7,t176752),(9,t176753)])
theorem t143522_ok : checkTreeNode 12 85 12 [1,6,4,0,5,9,8,0,3,0,2] [] [] t143522 = true := by
  dsimp only [t143522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176750_ok,t176751_ok,t176752_ok,t176753_ok]
  decide +kernel
def t143521 : CertTree := (.branch false t176746 [(3,t176747),(7,t176748),(9,t176749)])
theorem t143521_ok : checkTreeNode 12 85 12 [1,6,4,0,5,8,9,0,3,0,2] [] [] t143521 = true := by
  dsimp only [t143521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176746_ok,t176747_ok,t176748_ok,t176749_ok]
  decide +kernel
def t104361 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t104361_ok : checkTreeNode 12 85 11 [1,0,4,0,0,5,7,10,3,6,2] [] [] t104361 = true := by
  decide +kernel
def t104360 : CertTree := (.advance 8 11 t143529)
theorem t104360_ok : checkTreeNode 12 85 11 [1,0,4,0,10,5,7,0,3,6,2] [] [] t104360 = true := by
  dsimp only [t104360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143529_ok]
  decide +kernel
def t104359 : CertTree := (.advance 8 11 t143528)
theorem t104359_ok : checkTreeNode 12 85 11 [1,0,4,10,0,5,7,0,3,6,2] [] [] t104359 = true := by
  dsimp only [t104359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143528_ok]
  decide +kernel
def t104358 : CertTree := (.conflictDup 0 2 8 11)
theorem t104358_ok : checkTreeNode 12 85 11 [1,10,4,0,0,5,7,0,3,6,2] [] [] t104358 = true := by
  decide +kernel
def t104357 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t104357_ok : checkTreeNode 12 85 11 [1,0,4,0,0,5,7,0,3,6,2] [10] [] t104357 = true := by
  decide +kernel
def t104356 : CertTree := (.dual 8 [(1,p 0x1320e60e728d18830e1882),(2,p 0x39ce10840a1082)] [])
theorem t104356_ok : checkTreeNode 12 85 11 [1,0,4,0,7,5,0,10,3,6,2] [] [] t104356 = true := by
  decide +kernel
def t104355 : CertTree := (.advance 8 11 t143527)
theorem t104355_ok : checkTreeNode 12 85 11 [1,0,4,0,7,5,10,0,3,6,2] [] [] t104355 = true := by
  dsimp only [t104355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143527_ok]
  decide +kernel
def t104354 : CertTree := (.dual 10002 [(311,p 0x175c939841ca1ce4162882),(75,p 0xbaa41cc1ce5122082),(634,p 0xba641cc1ce5122082),(75,p 0xba639cc1ce5122082),(37,p 0x9a639cc1ce5122082),(74,p 0x9a639cc1ce50e1882),(249,p 0x99e39cc1ce50e1882),(75,p 0x4cf1ce60e1882),(174,p 0xf1ce60e1882),(75,p 0x1ce70e1882)] [])
theorem t104354_ok : checkTreeNode 12 85 11 [1,0,4,10,7,5,0,0,3,6,2] [] [] t104354 = true := by
  decide +kernel
def t104353 : CertTree := (.conflictDup 0 2 8 11)
theorem t104353_ok : checkTreeNode 12 85 11 [1,10,4,0,7,5,0,0,3,6,2] [] [] t104353 = true := by
  decide +kernel
def t104352 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t104352_ok : checkTreeNode 12 85 11 [1,0,4,0,7,5,0,0,3,6,2] [10] [] t104352 = true := by
  decide +kernel
def t104351 : CertTree := (.advance 0 3 t143526)
theorem t104351_ok : checkTreeNode 12 85 11 [1,6,4,0,9,5,8,0,3,0,2] [] [] t104351 = true := by
  dsimp only [t104351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143526_ok]
  decide +kernel
def t104350 : CertTree := (.advance 0 3 t143525)
theorem t104350_ok : checkTreeNode 12 85 11 [1,6,4,0,8,5,0,9,3,0,2] [] [] t104350 = true := by
  dsimp only [t104350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143525_ok]
  decide +kernel
def t104349 : CertTree := (.advance 0 3 t143524)
theorem t104349_ok : checkTreeNode 12 85 11 [1,6,4,0,8,5,9,0,3,0,2] [] [] t104349 = true := by
  dsimp only [t104349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143524_ok]
  decide +kernel
def t104348 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t104348_ok : checkTreeNode 12 85 11 [1,0,4,0,5,0,7,10,3,6,2] [] [] t104348 = true := by
  decide +kernel
def t104347 : CertTree := (.advance 8 11 t143523)
theorem t104347_ok : checkTreeNode 12 85 11 [1,0,4,0,5,10,7,0,3,6,2] [] [] t104347 = true := by
  dsimp only [t104347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143523_ok]
  decide +kernel
def t104346 : CertTree := (.dual 10001 [(833,p 0x2e5a0e3c7314398818c3162882),(834,p 0x1521071e398a18c40e1882)] [])
theorem t104346_ok : checkTreeNode 12 85 11 [1,0,4,10,5,0,7,0,3,6,2] [] [] t104346 = true := by
  decide +kernel
def t104345 : CertTree := (.conflictDup 0 2 8 11)
theorem t104345_ok : checkTreeNode 12 85 11 [1,10,4,0,5,0,7,0,3,6,2] [] [] t104345 = true := by
  decide +kernel
def t104344 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t104344_ok : checkTreeNode 12 85 11 [1,0,4,0,5,0,7,0,3,6,2] [10] [] t104344 = true := by
  decide +kernel
def t104343 : CertTree := (.conflictDup 0 3 9 11)
theorem t104343_ok : checkTreeNode 12 85 11 [1,7,4,0,5,9,6,0,3,10,2] [] [] t104343 = true := by
  decide +kernel
def t104342 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t104342_ok : checkTreeNode 12 85 11 [1,7,4,0,5,9,6,10,3,0,2] [] [] t104342 = true := by
  decide +kernel
def t104341 : CertTree := (.conflictDup 3 5 5 7)
theorem t104341_ok : checkTreeNode 12 85 11 [1,7,4,10,5,9,6,0,3,0,2] [] [] t104341 = true := by
  decide +kernel
def t104340 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t104340_ok : checkTreeNode 12 85 11 [1,7,4,0,5,9,6,0,3,0,2] [10] [] t104340 = true := by
  decide +kernel
def t104339 : CertTree := (.advance 0 3 t143522)
theorem t104339_ok : checkTreeNode 12 85 11 [1,6,4,0,5,9,8,0,3,0,2] [] [] t104339 = true := by
  dsimp only [t104339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143522_ok]
  decide +kernel
def t104338 : CertTree := (.advance 0 3 t143521)
theorem t104338_ok : checkTreeNode 12 85 11 [1,6,4,0,5,8,9,0,3,0,2] [] [] t104338 = true := by
  dsimp only [t104338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143521_ok]
  decide +kernel
def t66469 : CertTree := (.branch false t104357 [(1,t104358),(3,t104359),(4,t104360),(7,t104361)])
theorem t66469_ok : checkTreeNode 12 85 10 [1,0,4,0,0,5,7,0,3,6,2] [] [] t66469 = true := by
  dsimp only [t66469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104357_ok,t104358_ok,t104359_ok,t104360_ok,t104361_ok]
  decide +kernel
def t66468 : CertTree := (.branch false t104352 [(1,t104353),(3,t104354),(6,t104355),(7,t104356)])
theorem t66468_ok : checkTreeNode 12 85 10 [1,0,4,0,7,5,0,0,3,6,2] [] [] t66468 = true := by
  dsimp only [t66468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104352_ok,t104353_ok,t104354_ok,t104355_ok,t104356_ok]
  decide +kernel
def t66467 : CertTree := (.conflictDup 0 3 9 11)
theorem t66467_ok : checkTreeNode 12 85 10 [1,6,4,0,0,5,8,0,3,9,2] [] [] t66467 = true := by
  decide +kernel
def t66466 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e68841842082102)] [])
theorem t66466_ok : checkTreeNode 12 85 10 [1,6,4,0,0,5,8,9,3,0,2] [] [] t66466 = true := by
  decide +kernel
def t66465 : CertTree := (.advance 1 3 t104351)
theorem t66465_ok : checkTreeNode 12 85 10 [1,6,4,0,9,5,8,0,3,0,2] [] [] t66465 = true := by
  dsimp only [t66465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104351_ok]
  decide +kernel
def t66464 : CertTree := (.conflictDup 2 4 5 7)
theorem t66464_ok : checkTreeNode 12 85 10 [1,6,4,9,0,5,8,0,3,0,2] [] [] t66464 = true := by
  decide +kernel
def t66463 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t66463_ok : checkTreeNode 12 85 10 [1,6,4,0,0,5,8,0,3,0,2] [9] [] t66463 = true := by
  decide +kernel
def t66462 : CertTree := (.conflictDup 0 3 9 11)
theorem t66462_ok : checkTreeNode 12 85 10 [1,6,4,0,8,5,0,0,3,9,2] [] [] t66462 = true := by
  decide +kernel
def t66461 : CertTree := (.advance 1 3 t104350)
theorem t66461_ok : checkTreeNode 12 85 10 [1,6,4,0,8,5,0,9,3,0,2] [] [] t66461 = true := by
  dsimp only [t66461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104350_ok]
  decide +kernel
def t66460 : CertTree := (.advance 1 3 t104349)
theorem t66460_ok : checkTreeNode 12 85 10 [1,6,4,0,8,5,9,0,3,0,2] [] [] t66460 = true := by
  dsimp only [t66460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104349_ok]
  decide +kernel
def t66459 : CertTree := (.conflictDup 2 4 4 6)
theorem t66459_ok : checkTreeNode 12 85 10 [1,6,4,9,8,5,0,0,3,0,2] [] [] t66459 = true := by
  decide +kernel
def t66458 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t66458_ok : checkTreeNode 12 85 10 [1,6,4,0,8,5,0,0,3,0,2] [9] [] t66458 = true := by
  decide +kernel
def t66457 : CertTree := (.branch false t104344 [(1,t104345),(3,t104346),(5,t104347),(7,t104348)])
theorem t66457_ok : checkTreeNode 12 85 10 [1,0,4,0,5,0,7,0,3,6,2] [] [] t66457 = true := by
  dsimp only [t66457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104344_ok,t104345_ok,t104346_ok,t104347_ok,t104348_ok]
  decide +kernel
def t66456 : CertTree := (.conflictDup 1 3 9 11)
theorem t66456_ok : checkTreeNode 12 85 10 [1,7,4,0,5,0,6,0,3,9,2] [] [] t66456 = true := by
  decide +kernel
def t66455 : CertTree := (.conflictDup 0 3 7 9)
theorem t66455_ok : checkTreeNode 12 85 10 [1,7,4,0,5,0,6,9,3,0,2] [] [] t66455 = true := by
  decide +kernel
def t66454 : CertTree := (.branch false t104340 [(3,t104341),(7,t104342),(9,t104343)])
theorem t66454_ok : checkTreeNode 12 85 10 [1,7,4,0,5,9,6,0,3,0,2] [] [] t66454 = true := by
  dsimp only [t66454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104340_ok,t104341_ok,t104342_ok,t104343_ok]
  decide +kernel
def t66453 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t66453_ok : checkTreeNode 12 85 10 [1,7,4,9,5,0,6,0,3,0,2] [] [] t66453 = true := by
  decide +kernel
def t66452 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t66452_ok : checkTreeNode 12 85 10 [1,7,4,0,5,0,6,0,3,0,2] [9] [] t66452 = true := by
  decide +kernel
def t66451 : CertTree := (.conflictDup 0 3 9 11)
theorem t66451_ok : checkTreeNode 12 85 10 [1,6,4,0,5,0,8,0,3,9,2] [] [] t66451 = true := by
  decide +kernel
def t66450 : CertTree := (.dual 10002 [(909,p 0xb96a48b5205a8e4c931468a41852082902),(455,p 0x172d4916a40f1cc5162906)] [])
theorem t66450_ok : checkTreeNode 12 85 10 [1,6,4,0,5,0,8,9,3,0,2] [] [] t66450 = true := by
  decide +kernel
def t66449 : CertTree := (.advance 1 3 t104339)
theorem t66449_ok : checkTreeNode 12 85 10 [1,6,4,0,5,9,8,0,3,0,2] [] [] t66449 = true := by
  dsimp only [t66449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104339_ok]
  decide +kernel
def t66448 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t66448_ok : checkTreeNode 12 85 10 [1,6,4,9,5,0,8,0,3,0,2] [] [] t66448 = true := by
  decide +kernel
def t66447 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t66447_ok : checkTreeNode 12 85 10 [1,6,4,0,5,0,8,0,3,0,2] [9] [] t66447 = true := by
  decide +kernel
def t66446 : CertTree := (.conflictDup 0 3 9 11)
theorem t66446_ok : checkTreeNode 12 85 10 [1,6,4,0,5,8,0,0,3,9,2] [] [] t66446 = true := by
  decide +kernel
def t66445 : CertTree := (.dual 11 [(1,p 0xb96a48b520992730839468c41852082902),(1,p 0xb94a48739c2108),(2,p 0xa52839ce)] [])
theorem t66445_ok : checkTreeNode 12 85 10 [1,6,4,0,5,8,0,9,3,0,2] [] [] t66445 = true := by
  decide +kernel
def t66444 : CertTree := (.advance 1 3 t104338)
theorem t66444_ok : checkTreeNode 12 85 10 [1,6,4,0,5,8,9,0,3,0,2] [] [] t66444 = true := by
  dsimp only [t66444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104338_ok]
  decide +kernel
def t66443 : CertTree := (.conflictDup 2 4 4 6)
theorem t66443_ok : checkTreeNode 12 85 10 [1,6,4,9,5,8,0,0,3,0,2] [] [] t66443 = true := by
  decide +kernel
def t66442 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t66442_ok : checkTreeNode 12 85 10 [1,6,4,0,5,8,0,0,3,0,2] [9] [] t66442 = true := by
  decide +kernel
def t35723 : CertTree := (.advance 8 10 t66469)
theorem t35723_ok : checkTreeNode 12 85 9 [1,0,4,0,0,5,7,0,3,6,2] [] [] t35723 = true := by
  dsimp only [t35723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66469_ok]
  decide +kernel
def t35722 : CertTree := (.advance 8 10 t66468)
theorem t35722_ok : checkTreeNode 12 85 9 [1,0,4,0,7,5,0,0,3,6,2] [] [] t35722 = true := by
  dsimp only [t35722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66468_ok]
  decide +kernel
def t35721 : CertTree := (.conflictDup 5 7 7 9)
theorem t35721_ok : checkTreeNode 12 85 9 [1,0,4,0,0,5,6,8,3,7,2] [] [] t35721 = true := by
  decide +kernel
def t35720 : CertTree := (.dual 10003 [(417,p 0x2e5a0e2d0612828f1c83162882),(833,p 0x990838b10830e1882),(833,p 0x12840b10830e1882)] [])
theorem t35720_ok : checkTreeNode 12 85 9 [1,0,4,0,8,5,6,0,3,7,2] [] [] t35720 = true := by
  decide +kernel
def t35719 : CertTree := (.conflictDup 2 4 8 11)
theorem t35719_ok : checkTreeNode 12 85 9 [1,0,4,8,0,5,6,0,3,7,2] [] [] t35719 = true := by
  decide +kernel
def t35718 : CertTree := (.conflictDup 0 2 9 11)
theorem t35718_ok : checkTreeNode 12 85 9 [1,8,4,0,0,5,6,0,3,7,2] [] [] t35718 = true := by
  decide +kernel
def t35717 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t35717_ok : checkTreeNode 12 85 9 [1,0,4,0,0,5,6,0,3,7,2] [8] [] t35717 = true := by
  decide +kernel
def t35716 : CertTree := (.conflictDup 4 6 7 9)
theorem t35716_ok : checkTreeNode 12 85 9 [1,0,4,0,6,5,0,8,3,7,2] [] [] t35716 = true := by
  decide +kernel
def t35715 : CertTree := (.dual 10003 [(417,p 0x2e5a0e2d0612828f1c83162882),(833,p 0x990838b10830e1882),(833,p 0x12840b10830e1882)] [])
theorem t35715_ok : checkTreeNode 12 85 9 [1,0,4,0,6,5,8,0,3,7,2] [] [] t35715 = true := by
  decide +kernel
def t35714 : CertTree := (.conflictDup 2 4 8 11)
theorem t35714_ok : checkTreeNode 12 85 9 [1,0,4,8,6,5,0,0,3,7,2] [] [] t35714 = true := by
  decide +kernel
def t35713 : CertTree := (.conflictDup 0 2 9 11)
theorem t35713_ok : checkTreeNode 12 85 9 [1,8,4,0,6,5,0,0,3,7,2] [] [] t35713 = true := by
  decide +kernel
def t35712 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t35712_ok : checkTreeNode 12 85 9 [1,0,4,0,6,5,0,0,3,7,2] [8] [] t35712 = true := by
  decide +kernel
def t35711 : CertTree := (.conflictDup 1 3 9 11)
theorem t35711_ok : checkTreeNode 12 85 9 [1,6,4,0,0,5,0,0,3,8,2] [] [] t35711 = true := by
  decide +kernel
def t35710 : CertTree := (.conflictDup 0 3 7 9)
theorem t35710_ok : checkTreeNode 12 85 9 [1,6,4,0,0,5,0,8,3,0,2] [] [] t35710 = true := by
  decide +kernel
def t35709 : CertTree := (.branch false t66463 [(3,t66464),(4,t66465),(7,t66466),(9,t66467)])
theorem t35709_ok : checkTreeNode 12 85 9 [1,6,4,0,0,5,8,0,3,0,2] [] [] t35709 = true := by
  dsimp only [t35709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66463_ok,t66464_ok,t66465_ok,t66466_ok,t66467_ok]
  decide +kernel
def t35708 : CertTree := (.branch false t66458 [(3,t66459),(6,t66460),(7,t66461),(9,t66462)])
theorem t35708_ok : checkTreeNode 12 85 9 [1,6,4,0,8,5,0,0,3,0,2] [] [] t35708 = true := by
  dsimp only [t35708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66458_ok,t66459_ok,t66460_ok,t66461_ok,t66462_ok]
  decide +kernel
def t35707 : CertTree := (.dual 10000 [(476,p 0x2e5a9255324e61e3148),(476,p 0x2e5a924d320e61a3148),(1429,p 0x2e5a924d11ce61a3148)] [])
theorem t35707_ok : checkTreeNode 12 85 9 [1,6,4,8,0,5,0,0,3,0,2] [] [] t35707 = true := by
  decide +kernel
def t35706 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t35706_ok : checkTreeNode 12 85 9 [1,6,4,0,0,5,0,0,3,0,2] [8] [] t35706 = true := by
  decide +kernel
def t35705 : CertTree := (.advance 8 10 t66457)
theorem t35705_ok : checkTreeNode 12 85 9 [1,0,4,0,5,0,7,0,3,6,2] [] [] t35705 = true := by
  dsimp only [t35705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66457_ok]
  decide +kernel
def t35704 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t35704_ok : checkTreeNode 12 85 9 [1,0,4,0,5,0,6,8,3,7,2] [] [] t35704 = true := by
  decide +kernel
def t35703 : CertTree := (.dual 10003 [(417,p 0x2e5a0e2d0612828f1c83162882),(833,p 0x990838b10830e1882),(833,p 0x12840b10830e1882)] [])
theorem t35703_ok : checkTreeNode 12 85 9 [1,0,4,0,5,8,6,0,3,7,2] [] [] t35703 = true := by
  decide +kernel
def t35702 : CertTree := (.conflictDup 2 4 8 11)
theorem t35702_ok : checkTreeNode 12 85 9 [1,0,4,8,5,0,6,0,3,7,2] [] [] t35702 = true := by
  decide +kernel
def t35701 : CertTree := (.conflictDup 0 2 9 11)
theorem t35701_ok : checkTreeNode 12 85 9 [1,8,4,0,5,0,6,0,3,7,2] [] [] t35701 = true := by
  decide +kernel
def t35700 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t35700_ok : checkTreeNode 12 85 9 [1,0,4,0,5,0,6,0,3,7,2] [8] [] t35700 = true := by
  decide +kernel
def t35699 : CertTree := (.branch false t66452 [(3,t66453),(5,t66454),(7,t66455),(9,t66456)])
theorem t35699_ok : checkTreeNode 12 85 9 [1,7,4,0,5,0,6,0,3,0,2] [] [] t35699 = true := by
  dsimp only [t35699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66452_ok,t66453_ok,t66454_ok,t66455_ok,t66456_ok]
  decide +kernel
def t35698 : CertTree := (.conflictDup 4 6 7 9)
theorem t35698_ok : checkTreeNode 12 85 9 [1,0,4,0,5,6,0,8,3,7,2] [] [] t35698 = true := by
  decide +kernel
def t35697 : CertTree := (.dual 10003 [(417,p 0x2e5a0e2d0612828f1c83162882),(833,p 0x990838b10830e1882),(833,p 0x12840b10830e1882)] [])
theorem t35697_ok : checkTreeNode 12 85 9 [1,0,4,0,5,6,8,0,3,7,2] [] [] t35697 = true := by
  decide +kernel
def t35696 : CertTree := (.conflictDup 2 4 8 11)
theorem t35696_ok : checkTreeNode 12 85 9 [1,0,4,8,5,6,0,0,3,7,2] [] [] t35696 = true := by
  decide +kernel
def t35695 : CertTree := (.conflictDup 0 2 9 11)
theorem t35695_ok : checkTreeNode 12 85 9 [1,8,4,0,5,6,0,0,3,7,2] [] [] t35695 = true := by
  decide +kernel
def t35694 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t35694_ok : checkTreeNode 12 85 9 [1,0,4,0,5,6,0,0,3,7,2] [8] [] t35694 = true := by
  decide +kernel
def t35693 : CertTree := (.conflictDup 1 3 9 11)
theorem t35693_ok : checkTreeNode 12 85 9 [1,6,4,0,5,0,0,0,3,8,2] [] [] t35693 = true := by
  decide +kernel
def t35692 : CertTree := (.conflictDup 0 3 7 9)
theorem t35692_ok : checkTreeNode 12 85 9 [1,6,4,0,5,0,0,8,3,0,2] [] [] t35692 = true := by
  decide +kernel
def t35691 : CertTree := (.branch false t66447 [(3,t66448),(5,t66449),(7,t66450),(9,t66451)])
theorem t35691_ok : checkTreeNode 12 85 9 [1,6,4,0,5,0,8,0,3,0,2] [] [] t35691 = true := by
  dsimp only [t35691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66447_ok,t66448_ok,t66449_ok,t66450_ok,t66451_ok]
  decide +kernel
def t35690 : CertTree := (.branch false t66442 [(3,t66443),(6,t66444),(7,t66445),(9,t66446)])
theorem t35690_ok : checkTreeNode 12 85 9 [1,6,4,0,5,8,0,0,3,0,2] [] [] t35690 = true := by
  dsimp only [t35690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66442_ok,t66443_ok,t66444_ok,t66445_ok,t66446_ok]
  decide +kernel
def t35689 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t35689_ok : checkTreeNode 12 85 9 [1,6,4,8,5,0,0,0,3,0,2] [] [] t35689 = true := by
  decide +kernel
def t35688 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t35688_ok : checkTreeNode 12 85 9 [1,6,4,0,5,0,0,0,3,0,2] [8] [] t35688 = true := by
  decide +kernel
def t18047 : CertTree := (.dual 10001 [(1667,p 0x2641cc34d10830e1882),(833,p 0x1e39cc34d10830e1882)] [])
theorem t18047_ok : checkTreeNode 12 85 8 [1,0,4,0,0,5,0,7,3,6,2] [] [] t18047 = true := by
  decide +kernel
def t18046 : CertTree := (.advance 9 11 t35723)
theorem t18046_ok : checkTreeNode 12 85 8 [1,0,4,0,0,5,7,0,3,6,2] [] [] t18046 = true := by
  dsimp only [t18046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35723_ok]
  decide +kernel
def t18045 : CertTree := (.advance 9 11 t35722)
theorem t18045_ok : checkTreeNode 12 85 8 [1,0,4,0,7,5,0,0,3,6,2] [] [] t18045 = true := by
  dsimp only [t18045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35722_ok]
  decide +kernel
def t18044 : CertTree := (.conflictDup 2 4 8 11)
theorem t18044_ok : checkTreeNode 12 85 8 [1,0,4,7,0,5,0,0,3,6,2] [] [] t18044 = true := by
  decide +kernel
def t18043 : CertTree := (.conflictDup 0 2 9 11)
theorem t18043_ok : checkTreeNode 12 85 8 [1,7,4,0,0,5,0,0,3,6,2] [] [] t18043 = true := by
  decide +kernel
def t18042 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t18042_ok : checkTreeNode 12 85 8 [1,0,4,0,0,5,0,0,3,6,2] [7] [] t18042 = true := by
  decide +kernel
def t18041 : CertTree := (.branch false t35717 [(1,t35718),(3,t35719),(4,t35720),(7,t35721)])
theorem t18041_ok : checkTreeNode 12 85 8 [1,0,4,0,0,5,6,0,3,7,2] [] [] t18041 = true := by
  dsimp only [t18041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35717_ok,t35718_ok,t35719_ok,t35720_ok,t35721_ok]
  decide +kernel
def t18040 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t18040_ok : checkTreeNode 12 85 8 [1,0,4,0,0,5,6,7,3,0,2] [] [] t18040 = true := by
  decide +kernel
def t18039 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t18039_ok : checkTreeNode 12 85 8 [1,0,4,0,7,5,6,0,3,0,2] [] [] t18039 = true := by
  decide +kernel
def t18038 : CertTree := (.conflictDup 2 4 5 7)
theorem t18038_ok : checkTreeNode 12 85 8 [1,0,4,7,0,5,6,0,3,0,2] [] [] t18038 = true := by
  decide +kernel
def t18037 : CertTree := (.conflictDup 1 3 5 7)
theorem t18037_ok : checkTreeNode 12 85 8 [1,7,4,0,0,5,6,0,3,0,2] [] [] t18037 = true := by
  decide +kernel
def t18036 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t18036_ok : checkTreeNode 12 85 8 [1,0,4,0,0,5,6,0,3,0,2] [7] [] t18036 = true := by
  decide +kernel
def t18035 : CertTree := (.branch false t35712 [(1,t35713),(3,t35714),(6,t35715),(7,t35716)])
theorem t18035_ok : checkTreeNode 12 85 8 [1,0,4,0,6,5,0,0,3,7,2] [] [] t18035 = true := by
  dsimp only [t18035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35712_ok,t35713_ok,t35714_ok,t35715_ok,t35716_ok]
  decide +kernel
def t18034 : CertTree := (.dual 10001 [(1154,p 0x172d4916a41324e610728d1883122082),(769,p 0x5cb52439ce10840e1882)] [])
theorem t18034_ok : checkTreeNode 12 85 8 [1,0,4,0,6,5,0,7,3,0,2] [] [] t18034 = true := by
  decide +kernel
def t18033 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t18033_ok : checkTreeNode 12 85 8 [1,0,4,0,6,5,7,0,3,0,2] [] [] t18033 = true := by
  decide +kernel
def t18032 : CertTree := (.conflictDup 2 4 4 6)
theorem t18032_ok : checkTreeNode 12 85 8 [1,0,4,7,6,5,0,0,3,0,2] [] [] t18032 = true := by
  decide +kernel
def t18031 : CertTree := (.conflictDup 1 3 4 6)
theorem t18031_ok : checkTreeNode 12 85 8 [1,7,4,0,6,5,0,0,3,0,2] [] [] t18031 = true := by
  decide +kernel
def t18030 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t18030_ok : checkTreeNode 12 85 8 [1,0,4,0,6,5,0,0,3,0,2] [7] [] t18030 = true := by
  decide +kernel
def t18029 : CertTree := (.branch false t35706 [(3,t35707),(4,t35708),(6,t35709),(7,t35710),(9,t35711)])
theorem t18029_ok : checkTreeNode 12 85 8 [1,6,4,0,0,5,0,0,3,0,2] [] [] t18029 = true := by
  dsimp only [t18029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35706_ok,t35707_ok,t35708_ok,t35709_ok,t35710_ok,t35711_ok]
  decide +kernel
def t18028 : CertTree := (.dual 2 [(1,p 0x89a318a14840a1082)] [])
theorem t18028_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,0,7,3,6,2] [] [] t18028 = true := by
  decide +kernel
def t18027 : CertTree := (.advance 9 11 t35705)
theorem t18027_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,7,0,3,6,2] [] [] t18027 = true := by
  dsimp only [t18027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35705_ok]
  decide +kernel
def t18026 : CertTree := (.dual 8 [(1,p 0x5d31ce60e728d14830e1882),(1,p 0x4cf1ce60e728b10830e1882)] [])
theorem t18026_ok : checkTreeNode 12 85 8 [1,0,4,0,5,7,0,0,3,6,2] [] [] t18026 = true := by
  decide +kernel
def t18025 : CertTree := (.conflictDup 2 4 8 11)
theorem t18025_ok : checkTreeNode 12 85 8 [1,0,4,7,5,0,0,0,3,6,2] [] [] t18025 = true := by
  decide +kernel
def t18024 : CertTree := (.conflictDup 0 2 9 11)
theorem t18024_ok : checkTreeNode 12 85 8 [1,7,4,0,5,0,0,0,3,6,2] [] [] t18024 = true := by
  decide +kernel
def t18023 : CertTree := (.dual 48 [(2,p 0xbae990628f1883162882),(1,p 0xba688e628d1483122082),(2,p 0xba288e628d1083122082),(3,p 0x2289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t18023_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,0,0,3,6,2] [7] [] t18023 = true := by
  decide +kernel
def t18022 : CertTree := (.branch false t35700 [(1,t35701),(3,t35702),(5,t35703),(7,t35704)])
theorem t18022_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,6,0,3,7,2] [] [] t18022 = true := by
  dsimp only [t18022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35700_ok,t35701_ok,t35702_ok,t35703_ok,t35704_ok]
  decide +kernel
def t18021 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t18021_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,6,7,3,0,2] [] [] t18021 = true := by
  decide +kernel
def t18020 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t18020_ok : checkTreeNode 12 85 8 [1,0,4,0,5,7,6,0,3,0,2] [] [] t18020 = true := by
  decide +kernel
def t18019 : CertTree := (.dual 8 [(1,p 0x172d492e5a0e3c731439881cc3162882)] [])
theorem t18019_ok : checkTreeNode 12 85 8 [1,0,4,7,5,0,6,0,3,0,2] [] [] t18019 = true := by
  decide +kernel
def t18018 : CertTree := (.advance 0 2 t35699)
theorem t18018_ok : checkTreeNode 12 85 8 [1,7,4,0,5,0,6,0,3,0,2] [] [] t18018 = true := by
  dsimp only [t18018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35699_ok]
  decide +kernel
def t18017 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f1883162882),(1,p 0x2e5a925c941c88e628d1483122082),(2,p 0x2e5a925c841c88e628d1083122082),(3,p 0xb96a49121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t18017_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,6,0,3,0,2] [7] [] t18017 = true := by
  decide +kernel
def t18016 : CertTree := (.branch false t35694 [(1,t35695),(3,t35696),(6,t35697),(7,t35698)])
theorem t18016_ok : checkTreeNode 12 85 8 [1,0,4,0,5,6,0,0,3,7,2] [] [] t18016 = true := by
  dsimp only [t18016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35694_ok,t35695_ok,t35696_ok,t35697_ok,t35698_ok]
  decide +kernel
def t18015 : CertTree := (.dual 10001 [(1154,p 0x172d4916a41324e610728d1883122082),(769,p 0x5cb52439ce10840e1882)] [])
theorem t18015_ok : checkTreeNode 12 85 8 [1,0,4,0,5,6,0,7,3,0,2] [] [] t18015 = true := by
  decide +kernel
def t18014 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t18014_ok : checkTreeNode 12 85 8 [1,0,4,0,5,6,7,0,3,0,2] [] [] t18014 = true := by
  decide +kernel
def t18013 : CertTree := (.conflictDup 2 4 4 6)
theorem t18013_ok : checkTreeNode 12 85 8 [1,0,4,7,5,6,0,0,3,0,2] [] [] t18013 = true := by
  decide +kernel
def t18012 : CertTree := (.conflictDup 1 3 4 6)
theorem t18012_ok : checkTreeNode 12 85 8 [1,7,4,0,5,6,0,0,3,0,2] [] [] t18012 = true := by
  decide +kernel
def t18011 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t18011_ok : checkTreeNode 12 85 8 [1,0,4,0,5,6,0,0,3,0,2] [7] [] t18011 = true := by
  decide +kernel
def t18010 : CertTree := (.branch false t35688 [(3,t35689),(5,t35690),(6,t35691),(7,t35692),(9,t35693)])
theorem t18010_ok : checkTreeNode 12 85 8 [1,6,4,0,5,0,0,0,3,0,2] [] [] t18010 = true := by
  dsimp only [t18010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35688_ok,t35689_ok,t35690_ok,t35691_ok,t35692_ok,t35693_ok]
  decide +kernel
def t8438 : CertTree := (.branch false t18042 [(1,t18043),(3,t18044),(4,t18045),(6,t18046),(7,t18047)])
theorem t8438_ok : checkTreeNode 12 85 7 [1,0,4,0,0,5,0,0,3,6,2] [] [] t8438 = true := by
  dsimp only [t8438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18042_ok,t18043_ok,t18044_ok,t18045_ok,t18046_ok,t18047_ok]
  decide +kernel
def t8437 : CertTree := (.dual 10000 [(769,p 0x2e5a922d482649cc44d1883122082),(385,p 0x2e5a922d482649cc3cd1483122082),(384,p 0x2e5a922d482239cc34910830e1882),(385,p 0x16a50d10840e1882)] [])
theorem t8437_ok : checkTreeNode 12 85 7 [1,0,4,0,0,5,0,6,3,0,2] [] [] t8437 = true := by
  decide +kernel
def t8436 : CertTree := (.branch false t18036 [(1,t18037),(3,t18038),(4,t18039),(7,t18040),(9,t18041)])
theorem t8436_ok : checkTreeNode 12 85 7 [1,0,4,0,0,5,6,0,3,0,2] [] [] t8436 = true := by
  dsimp only [t8436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18036_ok,t18037_ok,t18038_ok,t18039_ok,t18040_ok,t18041_ok]
  decide +kernel
def t8435 : CertTree := (.branch false t18030 [(1,t18031),(3,t18032),(6,t18033),(7,t18034),(9,t18035)])
theorem t8435_ok : checkTreeNode 12 85 7 [1,0,4,0,6,5,0,0,3,0,2] [] [] t8435 = true := by
  dsimp only [t8435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18030_ok,t18031_ok,t18032_ok,t18033_ok,t18034_ok,t18035_ok]
  decide +kernel
def t8434 : CertTree := (.dual 10001 [(385,p 0x2e5a925d324e61e394818a3122082),(769,p 0x2e5a925d324e61e314818a3122082),(769,p 0x5cb52489e39cc18a50e1882)] [])
theorem t8434_ok : checkTreeNode 12 85 7 [1,0,4,6,0,5,0,0,3,0,2] [] [] t8434 = true := by
  decide +kernel
def t8433 : CertTree := (.advance 0 2 t18029)
theorem t8433_ok : checkTreeNode 12 85 7 [1,6,4,0,0,5,0,0,3,0,2] [] [] t8433 = true := by
  dsimp only [t8433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18029_ok]
  decide +kernel
def t8432 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f1883162882),(1,p 0x5cb524ba641cc3cd1483122082),(2,p 0x5cb524ba241cc3cd1083122082),(3,p 0x172d492288e730d14840e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t8432_ok : checkTreeNode 12 85 7 [1,0,4,0,0,5,0,0,3,0,2] [6] [] t8432 = true := by
  decide +kernel
def t8431 : CertTree := (.branch false t18023 [(1,t18024),(3,t18025),(5,t18026),(6,t18027),(7,t18028)])
theorem t8431_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,0,0,3,6,2] [] [] t8431 = true := by
  dsimp only [t8431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18023_ok,t18024_ok,t18025_ok,t18026_ok,t18027_ok,t18028_ok]
  decide +kernel
def t8430 : CertTree := (.dual 10002 [(556,p 0x2e5a922d482e992628d1883162882),(277,p 0x2e5a922d4826990628d1883162882),(278,p 0x2e5a922d482678c628b14830e1882),(556,p 0x5cb52479a318a10840e1882)] [])
theorem t8430_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,0,6,3,0,2] [] [] t8430 = true := by
  decide +kernel
def t8429 : CertTree := (.branch false t18017 [(1,t18018),(3,t18019),(5,t18020),(7,t18021),(9,t18022)])
theorem t8429_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,6,0,3,0,2] [] [] t8429 = true := by
  dsimp only [t8429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18017_ok,t18018_ok,t18019_ok,t18020_ok,t18021_ok,t18022_ok]
  decide +kernel
def t8428 : CertTree := (.branch false t18011 [(1,t18012),(3,t18013),(6,t18014),(7,t18015),(9,t18016)])
theorem t8428_ok : checkTreeNode 12 85 7 [1,0,4,0,5,6,0,0,3,0,2] [] [] t8428 = true := by
  dsimp only [t8428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18011_ok,t18012_ok,t18013_ok,t18014_ok,t18015_ok,t18016_ok]
  decide +kernel
def t8427 : CertTree := (.dual 10003 [(93,p 0x2e5a925d74c9314398818c3162882),(561,p 0x2e5a925d74c8314398818c3162882),(94,p 0x172d492eba6418a1cc4162882),(327,p 0xb96a4933cf1cc50e1882),(514,p 0xb96a4933cd18c50e1882),(93,p 0x2e5a923cd18c50a1082),(94,p 0x2e52921ce70a1082),(280,p 0x1084)] [])
theorem t8427_ok : checkTreeNode 12 85 7 [1,0,4,6,5,0,0,0,3,0,2] [] [] t8427 = true := by
  decide +kernel
def t8426 : CertTree := (.advance 0 2 t18010)
theorem t8426_ok : checkTreeNode 12 85 7 [1,6,4,0,5,0,0,0,3,0,2] [] [] t8426 = true := by
  dsimp only [t8426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18010_ok]
  decide +kernel
def t8425 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f1883162882),(1,p 0x5cb524ba688e628d1483122082),(2,p 0x5cb524ba288e628d1083122082),(3,p 0x172d492289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t8425_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,0,0,3,0,2] [6] [] t8425 = true := by
  decide +kernel
def t3186 : CertTree := (.branch false t8432 [(1,t8433),(3,t8434),(4,t8435),(6,t8436),(7,t8437),(9,t8438)])
theorem t3186_ok : checkTreeNode 12 85 6 [1,0,4,0,0,5,0,0,3,0,2] [] [] t3186 = true := by
  dsimp only [t3186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8432_ok,t8433_ok,t8434_ok,t8435_ok,t8436_ok,t8437_ok,t8438_ok]
  decide +kernel
def t3185 : CertTree := (.branch false t8425 [(1,t8426),(3,t8427),(5,t8428),(6,t8429),(7,t8430),(9,t8431)])
theorem t3185_ok : checkTreeNode 12 85 6 [1,0,4,0,5,0,0,0,3,0,2] [] [] t3185 = true := by
  dsimp only [t3185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8425_ok,t8426_ok,t8427_ok,t8428_ok,t8429_ok,t8430_ok,t8431_ok]
  decide +kernel
end Pure12L85
