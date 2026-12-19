import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230527 : CertTree := (.conflictDup 2 5 7 10)
theorem t230527_ok : checkTreeNode 11 72 19 [3,10,1,18,4,5,7,15,2,6] [] [] t230527 = true := by
  decide +kernel
def t230526 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t230526_ok : checkTreeNode 11 72 19 [3,10,1,0,4,5,7,15,2,6] [18] [] t230526 = true := by
  decide +kernel
def t230225 : CertTree := (.branch false t230526 [(3,t230527)])
theorem t230225_ok : checkTreeNode 11 72 18 [3,10,1,0,4,5,7,15,2,6] [] [] t230225 = true := by
  dsimp only [t230225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230526_ok,t230527_ok]
  decide +kernel
def t229599 : CertTree := (.advance 7 9 t230225)
theorem t229599_ok : checkTreeNode 11 72 17 [3,10,1,0,4,5,7,15,2,6] [] [] t229599 = true := by
  dsimp only [t229599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230225_ok]
  decide +kernel
def t227990 : CertTree := (.advance 4 7 t229599)
theorem t227990_ok : checkTreeNode 11 72 16 [3,10,1,0,4,5,7,15,2,6] [] [] t227990 = true := by
  dsimp only [t227990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229599_ok]
  decide +kernel
def t227989 : CertTree := (.conflictDup 2 4 4 7)
theorem t227989_ok : checkTreeNode 11 72 16 [3,10,1,15,4,5,7,0,2,6] [] [] t227989 = true := by
  decide +kernel
def t227988 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t227988_ok : checkTreeNode 11 72 16 [3,10,1,0,4,5,7,0,2,6] [15] [] t227988 = true := by
  decide +kernel
def t224852 : CertTree := (.branch false t227988 [(3,t227989),(7,t227990)])
theorem t224852_ok : checkTreeNode 11 72 15 [3,10,1,0,4,5,7,0,2,6] [] [] t224852 = true := by
  dsimp only [t224852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227988_ok,t227989_ok,t227990_ok]
  decide +kernel
def t217870 : CertTree := (.conflictDup 4 7 7 10)
theorem t217870_ok : checkTreeNode 11 72 14 [3,8,1,0,4,10,6,13,2,5] [] [] t217870 = true := by
  decide +kernel
def t217869 : CertTree := (.conflictDup 2 4 4 6)
theorem t217869_ok : checkTreeNode 11 72 14 [3,8,1,13,4,10,6,0,2,5] [] [] t217869 = true := by
  decide +kernel
def t217868 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t217868_ok : checkTreeNode 11 72 14 [3,8,1,0,4,10,6,0,2,5] [13] [] t217868 = true := by
  decide +kernel
def t217867 : CertTree := (.advance 0 3 t224852)
theorem t217867_ok : checkTreeNode 11 72 14 [3,10,1,0,4,5,7,0,2,6] [] [] t217867 = true := by
  dsimp only [t217867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224852_ok]
  decide +kernel
def t203492 : CertTree := (.branch false t217868 [(3,t217869),(7,t217870)])
theorem t203492_ok : checkTreeNode 11 72 13 [3,8,1,0,4,10,6,0,2,5] [] [] t203492 = true := by
  dsimp only [t203492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217868_ok,t217869_ok,t217870_ok]
  decide +kernel
def t203491 : CertTree := (.advance 0 2 t217867)
theorem t203491_ok : checkTreeNode 11 72 13 [3,10,1,0,4,5,7,0,2,6] [] [] t203491 = true := by
  dsimp only [t203491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217867_ok]
  decide +kernel
def t177472 : CertTree := (.advance 0 3 t203492)
theorem t177472_ok : checkTreeNode 11 72 12 [3,8,1,0,4,10,6,0,2,5] [] [] t177472 = true := by
  dsimp only [t177472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203492_ok]
  decide +kernel
def t177471 : CertTree := (.advance 5 7 t203491)
theorem t177471_ok : checkTreeNode 11 72 12 [3,10,1,0,4,5,7,0,2,6] [] [] t177471 = true := by
  dsimp only [t177471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203491_ok]
  decide +kernel
def t143191 : CertTree := (.conflictDup 0 3 7 9)
theorem t143191_ok : checkTreeNode 11 72 11 [3,8,1,0,4,0,6,10,2,5] [] [] t143191 = true := by
  decide +kernel
def t143190 : CertTree := (.advance 0 2 t177472)
theorem t143190_ok : checkTreeNode 11 72 11 [3,8,1,0,4,10,6,0,2,5] [] [] t143190 = true := by
  dsimp only [t143190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177472_ok]
  decide +kernel
def t143189 : CertTree := (.conflictDup 0 2 2 4)
theorem t143189_ok : checkTreeNode 11 72 11 [3,8,1,10,4,0,6,0,2,5] [] [] t143189 = true := by
  decide +kernel
def t143188 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143188_ok : checkTreeNode 11 72 11 [3,8,1,0,4,0,6,0,2,5] [10] [] t143188 = true := by
  decide +kernel
def t143187 : CertTree := (.conflictDup 5 7 7 9)
theorem t143187_ok : checkTreeNode 11 72 11 [3,0,1,0,4,5,7,10,2,6] [] [] t143187 = true := by
  decide +kernel
def t143186 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t143186_ok : checkTreeNode 11 72 11 [3,0,1,10,4,5,7,0,2,6] [] [] t143186 = true := by
  decide +kernel
def t143185 : CertTree := (.advance 1 3 t177471)
theorem t143185_ok : checkTreeNode 11 72 11 [3,10,1,0,4,5,7,0,2,6] [] [] t143185 = true := by
  dsimp only [t143185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177471_ok]
  decide +kernel
def t143184 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143184_ok : checkTreeNode 11 72 11 [3,0,1,0,4,5,7,0,2,6] [10] [] t143184 = true := by
  decide +kernel
def t103781 : CertTree := (.dual 16 [(3,p 0x88e628b14830e1882),(1,p 0xc630b14830e1882)] [])
theorem t103781_ok : checkTreeNode 11 72 10 [3,0,1,0,4,0,9,6,2,5] [] [] t103781 = true := by
  decide +kernel
def t103780 : CertTree := (.conflictDup 4 6 7 10)
theorem t103780_ok : checkTreeNode 11 72 10 [3,0,1,0,4,9,0,6,2,5] [] [] t103780 = true := by
  decide +kernel
def t103779 : CertTree := (.conflictDup 3 5 7 10)
theorem t103779_ok : checkTreeNode 11 72 10 [3,0,1,9,4,0,0,6,2,5] [] [] t103779 = true := by
  decide +kernel
def t103778 : CertTree := (.conflictDup 0 3 7 10)
theorem t103778_ok : checkTreeNode 11 72 10 [3,9,1,0,4,0,0,6,2,5] [] [] t103778 = true := by
  decide +kernel
def t103777 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t103777_ok : checkTreeNode 11 72 10 [3,0,1,0,4,0,0,6,2,5] [9] [] t103777 = true := by
  decide +kernel
def t103776 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t103776_ok : checkTreeNode 11 72 10 [3,0,1,0,4,8,6,9,2,5] [] [] t103776 = true := by
  decide +kernel
def t103775 : CertTree := (.conflictDup 2 5 5 7)
theorem t103775_ok : checkTreeNode 11 72 10 [3,0,1,9,4,8,6,0,2,5] [] [] t103775 = true := by
  decide +kernel
def t103774 : CertTree := (.conflictDup 0 2 4 6)
theorem t103774_ok : checkTreeNode 11 72 10 [3,9,1,0,4,8,6,0,2,5] [] [] t103774 = true := by
  decide +kernel
def t103773 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103773_ok : checkTreeNode 11 72 10 [3,0,1,0,4,8,6,0,2,5] [9] [] t103773 = true := by
  decide +kernel
def t103772 : CertTree := (.branch false t143188 [(3,t143189),(5,t143190),(7,t143191)])
theorem t103772_ok : checkTreeNode 11 72 10 [3,8,1,0,4,0,6,0,2,5] [] [] t103772 = true := by
  dsimp only [t103772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143188_ok,t143189_ok,t143190_ok,t143191_ok]
  decide +kernel
def t103771 : CertTree := (.dual 16 [(4,p 0xb14830e1882)] [])
theorem t103771_ok : checkTreeNode 11 72 10 [3,0,1,0,4,6,8,9,2,5] [] [] t103771 = true := by
  decide +kernel
def t103770 : CertTree := (.conflictDup 2 5 5 7)
theorem t103770_ok : checkTreeNode 11 72 10 [3,0,1,9,4,6,8,0,2,5] [] [] t103770 = true := by
  decide +kernel
def t103769 : CertTree := (.conflictDup 1 3 4 6)
theorem t103769_ok : checkTreeNode 11 72 10 [3,9,1,0,4,6,8,0,2,5] [] [] t103769 = true := by
  decide +kernel
def t103768 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103768_ok : checkTreeNode 11 72 10 [3,0,1,0,4,6,8,0,2,5] [9] [] t103768 = true := by
  decide +kernel
def t103767 : CertTree := (.conflictDup 4 6 7 9)
theorem t103767_ok : checkTreeNode 11 72 10 [3,0,1,0,4,7,5,9,2,6] [] [] t103767 = true := by
  decide +kernel
def t103766 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t103766_ok : checkTreeNode 11 72 10 [3,0,1,9,4,7,5,0,2,6] [] [] t103766 = true := by
  decide +kernel
def t103765 : CertTree := (.conflictDup 0 2 5 7)
theorem t103765_ok : checkTreeNode 11 72 10 [3,9,1,0,4,7,5,0,2,6] [] [] t103765 = true := by
  decide +kernel
def t103764 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103764_ok : checkTreeNode 11 72 10 [3,0,1,0,4,7,5,0,2,6] [9] [] t103764 = true := by
  decide +kernel
def t103763 : CertTree := (.branch false t143184 [(1,t143185),(3,t143186),(7,t143187)])
theorem t103763_ok : checkTreeNode 11 72 10 [3,0,1,0,4,5,7,0,2,6] [] [] t103763 = true := by
  dsimp only [t103763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143184_ok,t143185_ok,t143186_ok,t143187_ok]
  decide +kernel
def t103762 : CertTree := (.conflictDup 0 2 8 10)
theorem t103762_ok : checkTreeNode 11 72 10 [5,7,1,0,6,4,0,2,9,3] [] [] t103762 = true := by
  decide +kernel
def t103761 : CertTree := (.conflictDup 0 3 5 7)
theorem t103761_ok : checkTreeNode 11 72 10 [5,7,1,0,6,4,9,2,0,3] [] [] t103761 = true := by
  decide +kernel
def t103760 : CertTree := (.conflictDup 2 4 4 6)
theorem t103760_ok : checkTreeNode 11 72 10 [5,7,1,9,6,4,0,2,0,3] [] [] t103760 = true := by
  decide +kernel
def t103759 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t103759_ok : checkTreeNode 11 72 10 [5,7,1,0,6,4,0,2,0,3] [9] [] t103759 = true := by
  decide +kernel
def t103758 : CertTree := (.conflictDup 0 2 8 10)
theorem t103758_ok : checkTreeNode 11 72 10 [5,7,1,0,4,6,0,2,9,3] [] [] t103758 = true := by
  decide +kernel
def t103757 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t103757_ok : checkTreeNode 11 72 10 [5,7,1,0,4,6,9,2,0,3] [] [] t103757 = true := by
  decide +kernel
def t103756 : CertTree := (.conflictDup 2 4 4 6)
theorem t103756_ok : checkTreeNode 11 72 10 [5,7,1,9,4,6,0,2,0,3] [] [] t103756 = true := by
  decide +kernel
def t103755 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t103755_ok : checkTreeNode 11 72 10 [5,7,1,0,4,6,0,2,0,3] [9] [] t103755 = true := by
  decide +kernel
def t64770 : CertTree := (.branch false t103777 [(1,t103778),(3,t103779),(5,t103780),(6,t103781)])
theorem t64770_ok : checkTreeNode 11 72 9 [3,0,1,0,4,0,0,6,2,5] [] [] t64770 = true := by
  dsimp only [t64770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103777_ok,t103778_ok,t103779_ok,t103780_ok,t103781_ok]
  decide +kernel
def t64769 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64769_ok : checkTreeNode 11 72 9 [3,0,1,0,4,0,6,8,2,5] [] [] t64769 = true := by
  decide +kernel
def t64768 : CertTree := (.branch false t103773 [(1,t103774),(3,t103775),(7,t103776)])
theorem t64768_ok : checkTreeNode 11 72 9 [3,0,1,0,4,8,6,0,2,5] [] [] t64768 = true := by
  dsimp only [t64768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103773_ok,t103774_ok,t103775_ok,t103776_ok]
  decide +kernel
def t64767 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t64767_ok : checkTreeNode 11 72 9 [3,0,1,8,4,0,6,0,2,5] [] [] t64767 = true := by
  decide +kernel
def t64766 : CertTree := (.advance 1 3 t103772)
theorem t64766_ok : checkTreeNode 11 72 9 [3,8,1,0,4,0,6,0,2,5] [] [] t64766 = true := by
  dsimp only [t64766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103772_ok]
  decide +kernel
def t64765 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64765_ok : checkTreeNode 11 72 9 [3,0,1,0,4,0,6,0,2,5] [8] [] t64765 = true := by
  decide +kernel
def t64764 : CertTree := (.conflictDup 4 6 7 9)
theorem t64764_ok : checkTreeNode 11 72 9 [3,0,1,0,4,6,0,8,2,5] [] [] t64764 = true := by
  decide +kernel
def t64763 : CertTree := (.branch false t103768 [(1,t103769),(3,t103770),(7,t103771)])
theorem t64763_ok : checkTreeNode 11 72 9 [3,0,1,0,4,6,8,0,2,5] [] [] t64763 = true := by
  dsimp only [t64763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103768_ok,t103769_ok,t103770_ok,t103771_ok]
  decide +kernel
def t64762 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t64762_ok : checkTreeNode 11 72 9 [3,0,1,8,4,6,0,0,2,5] [] [] t64762 = true := by
  decide +kernel
def t64761 : CertTree := (.dual 2 [(1,p 0x131ce7122106),(1,p 0x39ce)] [])
theorem t64761_ok : checkTreeNode 11 72 9 [3,8,1,0,4,6,0,0,2,5] [] [] t64761 = true := by
  decide +kernel
def t64760 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64760_ok : checkTreeNode 11 72 9 [3,0,1,0,4,6,0,0,2,5] [8] [] t64760 = true := by
  decide +kernel
def t64759 : CertTree := (.branch false t103764 [(1,t103765),(3,t103766),(7,t103767)])
theorem t64759_ok : checkTreeNode 11 72 9 [3,0,1,0,4,7,5,0,2,6] [] [] t64759 = true := by
  dsimp only [t64759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103764_ok,t103765_ok,t103766_ok,t103767_ok]
  decide +kernel
def t64758 : CertTree := (.advance 4 6 t103763)
theorem t64758_ok : checkTreeNode 11 72 9 [3,0,1,0,4,5,7,0,2,6] [] [] t64758 = true := by
  dsimp only [t64758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103763_ok]
  decide +kernel
def t64757 : CertTree := (.branch false t103759 [(3,t103760),(6,t103761),(8,t103762)])
theorem t64757_ok : checkTreeNode 11 72 9 [5,7,1,0,6,4,0,2,0,3] [] [] t64757 = true := by
  dsimp only [t64757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103759_ok,t103760_ok,t103761_ok,t103762_ok]
  decide +kernel
def t64756 : CertTree := (.conflictDup 0 2 8 10)
theorem t64756_ok : checkTreeNode 11 72 9 [5,6,1,0,0,4,0,2,8,3] [] [] t64756 = true := by
  decide +kernel
def t64755 : CertTree := (.conflictDup 0 3 5 7)
theorem t64755_ok : checkTreeNode 11 72 9 [5,6,1,0,0,4,8,2,0,3] [] [] t64755 = true := by
  decide +kernel
def t64754 : CertTree := (.conflictDup 0 3 4 6)
theorem t64754_ok : checkTreeNode 11 72 9 [5,6,1,0,8,4,0,2,0,3] [] [] t64754 = true := by
  decide +kernel
def t64753 : CertTree := (.dual 8 [(1,p 0xa94941120e61a2948),(1,p 0x2a5250448398314a)] [])
theorem t64753_ok : checkTreeNode 11 72 9 [5,6,1,8,0,4,0,2,0,3] [] [] t64753 = true := by
  decide +kernel
def t64752 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t64752_ok : checkTreeNode 11 72 9 [5,6,1,0,0,4,0,2,0,3] [8] [] t64752 = true := by
  decide +kernel
def t64751 : CertTree := (.branch false t103755 [(3,t103756),(6,t103757),(8,t103758)])
theorem t64751_ok : checkTreeNode 11 72 9 [5,7,1,0,4,6,0,2,0,3] [] [] t64751 = true := by
  dsimp only [t64751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103755_ok,t103756_ok,t103757_ok,t103758_ok]
  decide +kernel
def t64750 : CertTree := (.conflictDup 0 2 8 10)
theorem t64750_ok : checkTreeNode 11 72 9 [5,6,1,0,4,0,0,2,8,3] [] [] t64750 = true := by
  decide +kernel
def t64749 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e44831458a41852082102),(714,p 0x29291a318a)] [])
theorem t64749_ok : checkTreeNode 11 72 9 [5,6,1,0,4,0,8,2,0,3] [] [] t64749 = true := by
  decide +kernel
def t64748 : CertTree := (.conflictDup 0 3 4 6)
theorem t64748_ok : checkTreeNode 11 72 9 [5,6,1,0,4,8,0,2,0,3] [] [] t64748 = true := by
  decide +kernel
def t64747 : CertTree := (.conflictDup 0 3 3 5)
theorem t64747_ok : checkTreeNode 11 72 9 [5,6,1,8,4,0,0,2,0,3] [] [] t64747 = true := by
  decide +kernel
def t64746 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t64746_ok : checkTreeNode 11 72 9 [5,6,1,0,4,0,0,2,0,3] [8] [] t64746 = true := by
  decide +kernel
def t33882 : CertTree := (.advance 7 9 t64770)
theorem t33882_ok : checkTreeNode 11 72 8 [3,0,1,0,4,0,0,6,2,5] [] [] t33882 = true := by
  dsimp only [t33882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64770_ok]
  decide +kernel
def t33881 : CertTree := (.branch false t64765 [(1,t64766),(3,t64767),(5,t64768),(7,t64769)])
theorem t33881_ok : checkTreeNode 11 72 8 [3,0,1,0,4,0,6,0,2,5] [] [] t33881 = true := by
  dsimp only [t33881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64765_ok,t64766_ok,t64767_ok,t64768_ok,t64769_ok]
  decide +kernel
def t33880 : CertTree := (.branch false t64760 [(1,t64761),(3,t64762),(6,t64763),(7,t64764)])
theorem t33880_ok : checkTreeNode 11 72 8 [3,0,1,0,4,6,0,0,2,5] [] [] t33880 = true := by
  dsimp only [t33880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64760_ok,t64761_ok,t64762_ok,t64763_ok,t64764_ok]
  decide +kernel
def t33879 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33879_ok : checkTreeNode 11 72 8 [3,0,1,0,4,0,5,7,2,6] [] [] t33879 = true := by
  decide +kernel
def t33878 : CertTree := (.advance 8 10 t64759)
theorem t33878_ok : checkTreeNode 11 72 8 [3,0,1,0,4,7,5,0,2,6] [] [] t33878 = true := by
  dsimp only [t33878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64759_ok]
  decide +kernel
def t33877 : CertTree := (.conflictDup 2 4 8 10)
theorem t33877_ok : checkTreeNode 11 72 8 [3,0,1,7,4,0,5,0,2,6] [] [] t33877 = true := by
  decide +kernel
def t33876 : CertTree := (.conflictDup 1 3 8 10)
theorem t33876_ok : checkTreeNode 11 72 8 [3,7,1,0,4,0,5,0,2,6] [] [] t33876 = true := by
  decide +kernel
def t33875 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33875_ok : checkTreeNode 11 72 8 [3,0,1,0,4,0,5,0,2,6] [7] [] t33875 = true := by
  decide +kernel
def t33874 : CertTree := (.conflictDup 4 6 7 9)
theorem t33874_ok : checkTreeNode 11 72 8 [3,0,1,0,4,5,0,7,2,6] [] [] t33874 = true := by
  decide +kernel
def t33873 : CertTree := (.advance 8 10 t64758)
theorem t33873_ok : checkTreeNode 11 72 8 [3,0,1,0,4,5,7,0,2,6] [] [] t33873 = true := by
  dsimp only [t33873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64758_ok]
  decide +kernel
def t33872 : CertTree := (.conflictDup 2 4 8 10)
theorem t33872_ok : checkTreeNode 11 72 8 [3,0,1,7,4,5,0,0,2,6] [] [] t33872 = true := by
  decide +kernel
def t33871 : CertTree := (.conflictDup 1 3 8 10)
theorem t33871_ok : checkTreeNode 11 72 8 [3,7,1,0,4,5,0,0,2,6] [] [] t33871 = true := by
  decide +kernel
def t33870 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t33870_ok : checkTreeNode 11 72 8 [3,0,1,0,4,5,0,0,2,6] [7] [] t33870 = true := by
  decide +kernel
def t33869 : CertTree := (.conflictDup 4 6 7 9)
theorem t33869_ok : checkTreeNode 11 72 8 [6,0,1,0,5,4,0,2,7,3] [] [] t33869 = true := by
  decide +kernel
def t33868 : CertTree := (.conflictDup 4 6 6 8)
theorem t33868_ok : checkTreeNode 11 72 8 [6,0,1,0,5,4,7,2,0,3] [] [] t33868 = true := by
  decide +kernel
def t33867 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t33867_ok : checkTreeNode 11 72 8 [6,0,1,7,5,4,0,2,0,3] [] [] t33867 = true := by
  decide +kernel
def t33866 : CertTree := (.dual 11 [(1,p 0x54a4a0a94730939468c41862082902),(2,p 0x4a52)] [])
theorem t33866_ok : checkTreeNode 11 72 8 [6,7,1,0,5,4,0,2,0,3] [] [] t33866 = true := by
  decide +kernel
def t33865 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33865_ok : checkTreeNode 11 72 8 [6,0,1,0,5,4,0,2,0,3] [7] [] t33865 = true := by
  decide +kernel
def t33864 : CertTree := (.conflictDup 6 8 8 10)
theorem t33864_ok : checkTreeNode 11 72 8 [5,0,1,0,0,4,7,2,6,3] [] [] t33864 = true := by
  decide +kernel
def t33863 : CertTree := (.conflictDup 4 6 7 10)
theorem t33863_ok : checkTreeNode 11 72 8 [5,0,1,0,7,4,0,2,6,3] [] [] t33863 = true := by
  decide +kernel
def t33862 : CertTree := (.conflictDup 2 4 7 9)
theorem t33862_ok : checkTreeNode 11 72 8 [5,0,1,7,0,4,0,2,6,3] [] [] t33862 = true := by
  decide +kernel
def t33861 : CertTree := (.conflictDup 1 3 7 9)
theorem t33861_ok : checkTreeNode 11 72 8 [5,7,1,0,0,4,0,2,6,3] [] [] t33861 = true := by
  decide +kernel
def t33860 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t33860_ok : checkTreeNode 11 72 8 [5,0,1,0,0,4,0,2,6,3] [7] [] t33860 = true := by
  decide +kernel
def t33859 : CertTree := (.conflictDup 4 6 8 10)
theorem t33859_ok : checkTreeNode 11 72 8 [5,0,1,0,6,4,0,2,7,3] [] [] t33859 = true := by
  decide +kernel
def t33858 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t33858_ok : checkTreeNode 11 72 8 [5,0,1,0,6,4,7,2,0,3] [] [] t33858 = true := by
  decide +kernel
def t33857 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t33857_ok : checkTreeNode 11 72 8 [5,0,1,7,6,4,0,2,0,3] [] [] t33857 = true := by
  decide +kernel
def t33856 : CertTree := (.advance 1 3 t64757)
theorem t33856_ok : checkTreeNode 11 72 8 [5,7,1,0,6,4,0,2,0,3] [] [] t33856 = true := by
  dsimp only [t33856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64757_ok]
  decide +kernel
def t33855 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33855_ok : checkTreeNode 11 72 8 [5,0,1,0,6,4,0,2,0,3] [7] [] t33855 = true := by
  decide +kernel
def t33854 : CertTree := (.branch false t64752 [(3,t64753),(4,t64754),(6,t64755),(8,t64756)])
theorem t33854_ok : checkTreeNode 11 72 8 [5,6,1,0,0,4,0,2,0,3] [] [] t33854 = true := by
  dsimp only [t33854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64752_ok,t64753_ok,t64754_ok,t64755_ok,t64756_ok]
  decide +kernel
def t33853 : CertTree := (.conflictDup 4 6 7 9)
theorem t33853_ok : checkTreeNode 11 72 8 [6,0,1,0,4,5,0,2,7,3] [] [] t33853 = true := by
  decide +kernel
def t33852 : CertTree := (.conflictDup 4 6 6 8)
theorem t33852_ok : checkTreeNode 11 72 8 [6,0,1,0,4,5,7,2,0,3] [] [] t33852 = true := by
  decide +kernel
def t33851 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t33851_ok : checkTreeNode 11 72 8 [6,0,1,7,4,5,0,2,0,3] [] [] t33851 = true := by
  decide +kernel
def t33850 : CertTree := (.dual 11 [(1,p 0x54a4a0a94730939468c41862082902),(2,p 0x4a52)] [])
theorem t33850_ok : checkTreeNode 11 72 8 [6,7,1,0,4,5,0,2,0,3] [] [] t33850 = true := by
  decide +kernel
def t33849 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33849_ok : checkTreeNode 11 72 8 [6,0,1,0,4,5,0,2,0,3] [7] [] t33849 = true := by
  decide +kernel
def t33848 : CertTree := (.conflictDup 6 8 8 10)
theorem t33848_ok : checkTreeNode 11 72 8 [5,0,1,0,4,0,7,2,6,3] [] [] t33848 = true := by
  decide +kernel
def t33847 : CertTree := (.conflictDup 4 6 7 10)
theorem t33847_ok : checkTreeNode 11 72 8 [5,0,1,0,4,7,0,2,6,3] [] [] t33847 = true := by
  decide +kernel
def t33846 : CertTree := (.conflictDup 3 5 7 10)
theorem t33846_ok : checkTreeNode 11 72 8 [5,0,1,7,4,0,0,2,6,3] [] [] t33846 = true := by
  decide +kernel
def t33845 : CertTree := (.conflictDup 1 3 7 9)
theorem t33845_ok : checkTreeNode 11 72 8 [5,7,1,0,4,0,0,2,6,3] [] [] t33845 = true := by
  decide +kernel
def t33844 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33844_ok : checkTreeNode 11 72 8 [5,0,1,0,4,0,0,2,6,3] [7] [] t33844 = true := by
  decide +kernel
def t33843 : CertTree := (.conflictDup 4 6 8 10)
theorem t33843_ok : checkTreeNode 11 72 8 [5,0,1,0,4,6,0,2,7,3] [] [] t33843 = true := by
  decide +kernel
def t33842 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t33842_ok : checkTreeNode 11 72 8 [5,0,1,0,4,6,7,2,0,3] [] [] t33842 = true := by
  decide +kernel
def t33841 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t33841_ok : checkTreeNode 11 72 8 [5,0,1,7,4,6,0,2,0,3] [] [] t33841 = true := by
  decide +kernel
def t33840 : CertTree := (.advance 1 3 t64751)
theorem t33840_ok : checkTreeNode 11 72 8 [5,7,1,0,4,6,0,2,0,3] [] [] t33840 = true := by
  dsimp only [t33840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64751_ok]
  decide +kernel
def t33839 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33839_ok : checkTreeNode 11 72 8 [5,0,1,0,4,6,0,2,0,3] [7] [] t33839 = true := by
  decide +kernel
def t33838 : CertTree := (.branch false t64746 [(3,t64747),(5,t64748),(6,t64749),(8,t64750)])
theorem t33838_ok : checkTreeNode 11 72 8 [5,6,1,0,4,0,0,2,0,3] [] [] t33838 = true := by
  dsimp only [t33838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64746_ok,t64747_ok,t64748_ok,t64749_ok,t64750_ok]
  decide +kernel
def t14948 : CertTree := (.advance 8 10 t33882)
theorem t14948_ok : checkTreeNode 11 72 7 [3,0,1,0,4,0,0,6,2,5] [] [] t14948 = true := by
  dsimp only [t14948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33882_ok]
  decide +kernel
def t14947 : CertTree := (.advance 8 10 t33881)
theorem t14947_ok : checkTreeNode 11 72 7 [3,0,1,0,4,0,6,0,2,5] [] [] t14947 = true := by
  dsimp only [t14947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33881_ok]
  decide +kernel
def t14946 : CertTree := (.advance 8 10 t33880)
theorem t14946_ok : checkTreeNode 11 72 7 [3,0,1,0,4,6,0,0,2,5] [] [] t14946 = true := by
  dsimp only [t14946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33880_ok]
  decide +kernel
def t14945 : CertTree := (.conflictDup 2 4 8 10)
theorem t14945_ok : checkTreeNode 11 72 7 [3,0,1,6,4,0,0,0,2,5] [] [] t14945 = true := by
  decide +kernel
def t14944 : CertTree := (.conflictDup 1 3 8 10)
theorem t14944_ok : checkTreeNode 11 72 7 [3,6,1,0,4,0,0,0,2,5] [] [] t14944 = true := by
  decide +kernel
def t14943 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t14943_ok : checkTreeNode 11 72 7 [3,0,1,0,4,0,0,0,2,5] [6] [] t14943 = true := by
  decide +kernel
def t14942 : CertTree := (.branch false t33875 [(1,t33876),(3,t33877),(5,t33878),(7,t33879)])
theorem t14942_ok : checkTreeNode 11 72 7 [3,0,1,0,4,0,5,0,2,6] [] [] t14942 = true := by
  dsimp only [t14942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33875_ok,t33876_ok,t33877_ok,t33878_ok,t33879_ok]
  decide +kernel
def t14941 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t14941_ok : checkTreeNode 11 72 7 [3,0,1,0,4,0,5,6,2,0] [] [] t14941 = true := by
  decide +kernel
def t14940 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t14940_ok : checkTreeNode 11 72 7 [3,0,1,0,4,6,5,0,2,0] [] [] t14940 = true := by
  decide +kernel
def t14939 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398818c3162882),(2,p 0xa94a495290722398a18c4122082),(2,p 0x15294914840f18c50e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t14939_ok : checkTreeNode 11 72 7 [3,0,1,6,4,0,5,0,2,0] [] [] t14939 = true := by
  decide +kernel
def t14938 : CertTree := (.dual 5 [(1,p 0xa94a49525071e398a2c520c2104),(1,p 0x54a524318c)] [])
theorem t14938_ok : checkTreeNode 11 72 7 [3,6,1,0,4,0,5,0,2,0] [] [] t14938 = true := by
  decide +kernel
def t14937 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t14937_ok : checkTreeNode 11 72 7 [3,0,1,0,4,0,5,0,2,0] [6] [] t14937 = true := by
  decide +kernel
def t14936 : CertTree := (.branch false t33870 [(1,t33871),(3,t33872),(6,t33873),(7,t33874)])
theorem t14936_ok : checkTreeNode 11 72 7 [3,0,1,0,4,5,0,0,2,6] [] [] t14936 = true := by
  dsimp only [t14936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33870_ok,t33871_ok,t33872_ok,t33873_ok,t33874_ok]
  decide +kernel
def t14935 : CertTree := (.dual 10 [(1,p 0x15294914a41524e612728d1883162882),(1,p 0x54a5241884),(2,p 0x2a5292)] [])
theorem t14935_ok : checkTreeNode 11 72 7 [3,0,1,0,4,5,0,6,2,0] [] [] t14935 = true := by
  decide +kernel
def t14934 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t14934_ok : checkTreeNode 11 72 7 [3,0,1,0,4,5,6,0,2,0] [] [] t14934 = true := by
  decide +kernel
def t14933 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t14933_ok : checkTreeNode 11 72 7 [3,0,1,6,4,5,0,0,2,0] [] [] t14933 = true := by
  decide +kernel
def t14932 : CertTree := (.conflictDup 0 2 4 6)
theorem t14932_ok : checkTreeNode 11 72 7 [3,6,1,0,4,5,0,0,2,0] [] [] t14932 = true := by
  decide +kernel
def t14931 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t14931_ok : checkTreeNode 11 72 7 [3,0,1,0,4,5,0,0,2,0] [6] [] t14931 = true := by
  decide +kernel
def t14930 : CertTree := (.conflictDup 4 6 8 10)
theorem t14930_ok : checkTreeNode 11 72 7 [0,0,1,0,5,4,0,2,6,3] [] [] t14930 = true := by
  decide +kernel
def t14929 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e31062cb),(2,p 0x2a525029271a2906249),(2,p 0x54a4a029081c7),(1,p 0xa4a42108145),(9,p 0x3)] [])
theorem t14929_ok : checkTreeNode 11 72 7 [0,0,1,0,5,4,6,2,0,3] [] [] t14929 = true := by
  decide +kernel
def t14928 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c82cb),(2,p 0x2a525054839839ca249),(2,p 0x1529281e39cc1c7),(1,p 0xa4a439ce145),(9,p 0x3)] [])
theorem t14928_ok : checkTreeNode 11 72 7 [0,0,1,6,5,4,0,2,0,3] [] [] t14928 = true := by
  decide +kernel
def t14927 : CertTree := (.dual 10 [(1,p 0xa94941528e610728d18830c4109),(2,p 0x129485),(1,p 0x5)] [])
theorem t14927_ok : checkTreeNode 11 72 7 [0,6,1,0,5,4,0,2,0,3] [] [] t14927 = true := by
  decide +kernel
def t14926 : CertTree := (.branch false t33865 [(1,t33866),(3,t33867),(6,t33868),(8,t33869)])
theorem t14926_ok : checkTreeNode 11 72 7 [6,0,1,0,5,4,0,2,0,3] [] [] t14926 = true := by
  dsimp only [t14926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33865_ok,t33866_ok,t33867_ok,t33868_ok,t33869_ok]
  decide +kernel
def t14925 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e31062cb),(2,p 0x1529282a41cc1ce51a2906249),(2,p 0x2a52503c739829081c7),(1,p 0x14948739c2108145),(9,p 0x3)] [])
theorem t14925_ok : checkTreeNode 11 72 7 [0,0,1,0,5,4,0,2,0,3] [6] [] t14925 = true := by
  decide +kernel
def t14924 : CertTree := (.branch false t33860 [(1,t33861),(3,t33862),(4,t33863),(6,t33864)])
theorem t14924_ok : checkTreeNode 11 72 7 [5,0,1,0,0,4,0,2,6,3] [] [] t14924 = true := by
  dsimp only [t14924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33860_ok,t33861_ok,t33862_ok,t33863_ok,t33864_ok]
  decide +kernel
def t14923 : CertTree := (.dual 10003 [(541,p 0xa94940a49c524c44f1883162882),(405,p 0xa94940a49c524c44b1483122082),(811,p 0x2a4a5034910830e1882)] [])
theorem t14923_ok : checkTreeNode 11 72 7 [5,0,1,0,0,4,6,2,0,3] [] [] t14923 = true := by
  decide +kernel
def t14922 : CertTree := (.branch false t33855 [(1,t33856),(3,t33857),(6,t33858),(8,t33859)])
theorem t14922_ok : checkTreeNode 11 72 7 [5,0,1,0,6,4,0,2,0,3] [] [] t14922 = true := by
  dsimp only [t14922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33855_ok,t33856_ok,t33857_ok,t33858_ok,t33859_ok]
  decide +kernel
def t14921 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t14921_ok : checkTreeNode 11 72 7 [5,0,1,6,0,4,0,2,0,3] [] [] t14921 = true := by
  decide +kernel
def t14920 : CertTree := (.advance 1 3 t33854)
theorem t14920_ok : checkTreeNode 11 72 7 [5,6,1,0,0,4,0,2,0,3] [] [] t14920 = true := by
  dsimp only [t14920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33854_ok]
  decide +kernel
def t14919 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t14919_ok : checkTreeNode 11 72 7 [5,0,1,0,0,4,0,2,0,3] [6] [] t14919 = true := by
  decide +kernel
def t14918 : CertTree := (.conflictDup 4 6 8 10)
theorem t14918_ok : checkTreeNode 11 72 7 [0,0,1,0,4,5,0,2,6,3] [] [] t14918 = true := by
  decide +kernel
def t14917 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e31062cb),(2,p 0x2a525029271a2906249),(2,p 0x54a4a029081c7),(1,p 0xa4a42108145),(9,p 0x3)] [])
theorem t14917_ok : checkTreeNode 11 72 7 [0,0,1,0,4,5,6,2,0,3] [] [] t14917 = true := by
  decide +kernel
def t14916 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c82cb),(2,p 0x2a525054839839ca249),(2,p 0x1529281e39cc1c7),(1,p 0xa4a439ce145),(9,p 0x3)] [])
theorem t14916_ok : checkTreeNode 11 72 7 [0,0,1,6,4,5,0,2,0,3] [] [] t14916 = true := by
  decide +kernel
def t14915 : CertTree := (.dual 10000 [(638,p 0xa94941528e614728f18830c410b),(213,p 0xa94941520e610728d18830c410b),(1170,p 0x149485),(3405,p 0x3)] [])
theorem t14915_ok : checkTreeNode 11 72 7 [0,6,1,0,4,5,0,2,0,3] [] [] t14915 = true := by
  decide +kernel
def t14914 : CertTree := (.branch false t33849 [(1,t33850),(3,t33851),(6,t33852),(8,t33853)])
theorem t14914_ok : checkTreeNode 11 72 7 [6,0,1,0,4,5,0,2,0,3] [] [] t14914 = true := by
  dsimp only [t14914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33849_ok,t33850_ok,t33851_ok,t33852_ok,t33853_ok]
  decide +kernel
def t14913 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e31062cb),(2,p 0x1529282a41cc1ce51a2906249),(2,p 0x2a52503c739829081c7),(1,p 0x14948739c2108145),(9,p 0x3)] [])
theorem t14913_ok : checkTreeNode 11 72 7 [0,0,1,0,4,5,0,2,0,3] [6] [] t14913 = true := by
  decide +kernel
def t14912 : CertTree := (.branch false t33844 [(1,t33845),(3,t33846),(5,t33847),(6,t33848)])
theorem t14912_ok : checkTreeNode 11 72 7 [5,0,1,0,4,0,0,2,6,3] [] [] t14912 = true := by
  dsimp only [t14912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33844_ok,t33845_ok,t33846_ok,t33847_ok,t33848_ok]
  decide +kernel
def t14911 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t14911_ok : checkTreeNode 11 72 7 [5,0,1,0,4,0,6,2,0,3] [] [] t14911 = true := by
  decide +kernel
def t14910 : CertTree := (.branch false t33839 [(1,t33840),(3,t33841),(6,t33842),(8,t33843)])
theorem t14910_ok : checkTreeNode 11 72 7 [5,0,1,0,4,6,0,2,0,3] [] [] t14910 = true := by
  dsimp only [t14910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33839_ok,t33840_ok,t33841_ok,t33842_ok,t33843_ok]
  decide +kernel
def t14909 : CertTree := (.dual 10002 [(313,p 0xa949415548314398818c3162882),(937,p 0xa949415447314318818c3162882),(1875,p 0x4a52)] [])
theorem t14909_ok : checkTreeNode 11 72 7 [5,0,1,6,4,0,0,2,0,3] [] [] t14909 = true := by
  decide +kernel
def t14908 : CertTree := (.advance 1 3 t33838)
theorem t14908_ok : checkTreeNode 11 72 7 [5,6,1,0,4,0,0,2,0,3] [] [] t14908 = true := by
  dsimp only [t14908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33838_ok]
  decide +kernel
def t14907 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t14907_ok : checkTreeNode 11 72 7 [5,0,1,0,4,0,0,2,0,3] [6] [] t14907 = true := by
  decide +kernel
def t5061 : CertTree := (.branch false t14943 [(1,t14944),(3,t14945),(5,t14946),(6,t14947),(7,t14948)])
theorem t5061_ok : checkTreeNode 11 72 6 [3,0,1,0,4,0,0,0,2,5] [] [] t5061 = true := by
  dsimp only [t5061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14943_ok,t14944_ok,t14945_ok,t14946_ok,t14947_ok,t14948_ok]
  decide +kernel
def t5060 : CertTree := (.dual 8 [(2,p 0x2a529229482678c628b14830e1882),(1,p 0x54a524318c)] [])
theorem t5060_ok : checkTreeNode 11 72 6 [3,0,1,0,4,0,0,5,2,0] [] [] t5060 = true := by
  decide +kernel
def t5059 : CertTree := (.branch false t14937 [(1,t14938),(3,t14939),(5,t14940),(7,t14941),(9,t14942)])
theorem t5059_ok : checkTreeNode 11 72 6 [3,0,1,0,4,0,5,0,2,0] [] [] t5059 = true := by
  dsimp only [t5059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14937_ok,t14938_ok,t14939_ok,t14940_ok,t14941_ok,t14942_ok]
  decide +kernel
def t5058 : CertTree := (.branch false t14931 [(1,t14932),(3,t14933),(6,t14934),(7,t14935),(9,t14936)])
theorem t5058_ok : checkTreeNode 11 72 6 [3,0,1,0,4,5,0,0,2,0] [] [] t5058 = true := by
  dsimp only [t5058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14931_ok,t14932_ok,t14933_ok,t14934_ok,t14935_ok,t14936_ok]
  decide +kernel
def t5057 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398818c3162882),(2,p 0x1529492aaa2398a18c4122082),(2,p 0xa94a4953cf18c50e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t5057_ok : checkTreeNode 11 72 6 [3,0,1,5,4,0,0,0,2,0] [] [] t5057 = true := by
  decide +kernel
def t5056 : CertTree := (.dual 10002 [(476,p 0x2a52925533c731458a41852082902),(953,p 0x1529492a99e398a2c520c2104),(1428,p 0x2a52924cf3463142108),(1429,p 0x1529491e318c)] [])
theorem t5056_ok : checkTreeNode 11 72 6 [3,5,1,0,4,0,0,0,2,0] [] [] t5056 = true := by
  decide +kernel
def t5055 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f1883162882),(2,p 0x54a524aaa88e628d1483122082),(2,p 0x1529492a79e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t5055_ok : checkTreeNode 11 72 6 [3,0,1,0,4,0,0,0,2,0] [5] [] t5055 = true := by
  decide +kernel
def t5054 : CertTree := (.dual 10000 [(833,p 0x54a39889a3106249),(834,p 0x3c739869221061c7),(833,p 0x69221061c3)] [])
theorem t5054_ok : checkTreeNode 11 72 6 [0,0,1,0,0,4,0,2,5,3] [] [] t5054 = true := by
  decide +kernel
def t5053 : CertTree := (.dual 30 [(1,p 0x15292814938a49889e31062cb),(2,p 0xa94940a49c79a2906249),(2,p 0x1529281a29081c7),(1,p 0x2929162108145),(9,p 0x3)] [])
theorem t5053_ok : checkTreeNode 11 72 6 [0,0,1,0,0,4,5,2,0,3] [] [] t5053 = true := by
  decide +kernel
def t5052 : CertTree := (.branch false t14925 [(0,t14926),(1,t14927),(3,t14928),(6,t14929),(8,t14930)])
theorem t5052_ok : checkTreeNode 11 72 6 [0,0,1,0,5,4,0,2,0,3] [] [] t5052 = true := by
  dsimp only [t5052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14925_ok,t14926_ok,t14927_ok,t14928_ok,t14929_ok,t14930_ok]
  decide +kernel
def t5051 : CertTree := (.dual 9999 [(833,p 0x1529282a49cc3c629031462c9),(417,p 0x1529282641cc3462903146249),(208,p 0x1529282239cc3452902946249),(209,p 0xa4a439ce1c3),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t5051_ok : checkTreeNode 11 72 6 [0,0,1,5,0,4,0,2,0,3] [] [] t5051 = true := by
  decide +kernel
def t5050 : CertTree := (.dual 10004 [(758,p 0x1529282a51cc44d18830c4109),(606,p 0x1529282241cc3491083084107),(303,p 0x1529281a4884187),(303,p 0x25290c5283),(3939,p 0x3)] [])
theorem t5050_ok : checkTreeNode 11 72 6 [0,5,1,0,0,4,0,2,0,3] [] [] t5050 = true := by
  decide +kernel
def t5049 : CertTree := (.branch false t14919 [(1,t14920),(3,t14921),(4,t14922),(6,t14923),(8,t14924)])
theorem t5049_ok : checkTreeNode 11 72 6 [5,0,1,0,0,4,0,2,0,3] [] [] t5049 = true := by
  dsimp only [t5049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14919_ok,t14920_ok,t14921_ok,t14922_ok,t14923_ok,t14924_ok]
  decide +kernel
def t5048 : CertTree := (.dual 30 [(1,p 0x2a525054a39889e31062cb),(2,p 0x2a525054839879a2906249),(2,p 0xa94940f1ce61a29081c7),(1,p 0x52521ce7162108145),(9,p 0x3)] [])
theorem t5048_ok : checkTreeNode 11 72 6 [0,0,1,0,0,4,0,2,0,3] [5] [] t5048 = true := by
  decide +kernel
def t5047 : CertTree := (.dual 10000 [(392,p 0x55528c51a31062c9),(196,p 0x55320c51a31062c9),(1177,p 0x4cd18c51629061c7),(588,p 0x1a318a1c3)] [])
theorem t5047_ok : checkTreeNode 11 72 6 [0,0,1,0,4,0,0,2,5,3] [] [] t5047 = true := by
  decide +kernel
def t5046 : CertTree := (.dual 10003 [(196,p 0x15292814939524c51a2906249),(1177,p 0x1529281493911cc51a2906249),(196,p 0x1529281493911cc51221061c7),(3529,p 0x3)] [])
theorem t5046_ok : checkTreeNode 11 72 6 [0,0,1,0,4,0,5,2,0,3] [] [] t5046 = true := by
  decide +kernel
def t5045 : CertTree := (.branch false t14913 [(0,t14914),(1,t14915),(3,t14916),(6,t14917),(8,t14918)])
theorem t5045_ok : checkTreeNode 11 72 6 [0,0,1,0,4,5,0,2,0,3] [] [] t5045 = true := by
  dsimp only [t5045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14913_ok,t14914_ok,t14915_ok,t14916_ok,t14917_ok,t14918_ok]
  decide +kernel
def t5044 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731031862cb),(2,p 0xa9494154473143188249),(2,p 0x54a4a079e318a1c7),(1,p 0x29291e318c145),(9,p 0x3)] [])
theorem t5044_ok : checkTreeNode 11 72 6 [0,0,1,5,4,0,0,2,0,3] [] [] t5044 = true := by
  decide +kernel
def t5043 : CertTree := (.dual 10 [(1,p 0x1529282a890628d18830a410b),(1,p 0x1529282268c6287),(2,p 0x3)] [])
theorem t5043_ok : checkTreeNode 11 72 6 [0,5,1,0,4,0,0,2,0,3] [] [] t5043 = true := by
  decide +kernel
def t5042 : CertTree := (.branch false t14907 [(1,t14908),(3,t14909),(5,t14910),(6,t14911),(8,t14912)])
theorem t5042_ok : checkTreeNode 11 72 6 [5,0,1,0,4,0,0,2,0,3] [] [] t5042 = true := by
  dsimp only [t5042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14907_ok,t14908_ok,t14909_ok,t14910_ok,t14911_ok,t14912_ok]
  decide +kernel
def t5041 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e31062cb),(2,p 0x2a52505511cc51a2906249),(2,p 0xa94940f3c631429081c7),(1,p 0x52523c63182108145),(9,p 0x3)] [])
theorem t5041_ok : checkTreeNode 11 72 6 [0,0,1,0,4,0,0,2,0,3] [5] [] t5041 = true := by
  decide +kernel
def t1323 : CertTree := (.branch false t5055 [(1,t5056),(3,t5057),(5,t5058),(6,t5059),(7,t5060),(9,t5061)])
theorem t1323_ok : checkTreeNode 11 72 5 [3,0,1,0,4,0,0,0,2,0] [] [] t1323 = true := by
  dsimp only [t1323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5055_ok,t5056_ok,t5057_ok,t5058_ok,t5059_ok,t5060_ok,t5061_ok]
  decide +kernel
def t1322 : CertTree := (.dual 10000 [(385,p 0x54a524aaa99e39481ca3162882),(1153,p 0x54a524aa689a314814a3122082),(385,p 0x294a1e318c),(4615,p 0x5294)] [])
theorem t1322_ok : checkTreeNode 11 72 5 [3,0,1,4,0,0,0,0,2,0] [] [] t1322 = true := by
  decide +kernel
def t1321 : CertTree := (.dual 9 [(1,p 0x54a524aa679e58a41842082102),(1,p 0x1529492679e6922106),(1,p 0x54a52499e6962108),(1,p 0x54a52479a294a)] [])
theorem t1321_ok : checkTreeNode 11 72 5 [3,4,1,0,0,0,0,0,2,0] [] [] t1321 = true := by
  decide +kernel
def t1320 : CertTree := (.dual 30 [(1,p 0xa94a49555544f1883162882),(2,p 0xa94a4955513cd1483122082),(2,p 0x2a529254f3cd14840e1882),(1,p 0xa94a48f34b10840a1082),(9,p 0x5294)] [])
theorem t1320_ok : checkTreeNode 11 72 5 [3,0,1,0,0,0,0,0,2,0] [4] [] t1320 = true := by
  decide +kernel
def t1319 : CertTree := (.dual 10002 [(417,p 0xaa669a3106249),(625,p 0xaa269629061c7),(833,p 0x99a69629061c7),(417,p 0x89a69221061c7),(833,p 0x68a5283),(1250,p 0xc6303)] [])
theorem t1319_ok : checkTreeNode 11 72 5 [0,0,1,0,0,0,0,2,4,3] [] [] t1319 = true := by
  decide +kernel
def t1318 : CertTree := (.dual 10002 [(333,p 0x2a525029272289a2906249),(1000,p 0x2a525029272279a2906249),(334,p 0x2a525029272279221061c7),(333,p 0x294a1c3)] [])
theorem t1318_ok : checkTreeNode 11 72 5 [0,0,1,0,0,0,4,2,0,3] [] [] t1318 = true := by
  decide +kernel
def t1317 : CertTree := (.branch false t5048 [(0,t5049),(1,t5050),(3,t5051),(4,t5052),(6,t5053),(8,t5054)])
theorem t1317_ok : checkTreeNode 11 72 5 [0,0,1,0,0,4,0,2,0,3] [] [] t1317 = true := by
  dsimp only [t1317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5048_ok,t5049_ok,t5050_ok,t5051_ok,t5052_ok,t5053_ok,t5054_ok]
  decide +kernel
def t1316 : CertTree := (.branch false t5041 [(0,t5042),(1,t5043),(3,t5044),(5,t5045),(6,t5046),(8,t5047)])
theorem t1316_ok : checkTreeNode 11 72 5 [0,0,1,0,4,0,0,2,0,3] [] [] t1316 = true := by
  dsimp only [t1316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5041_ok,t5042_ok,t5043_ok,t5044_ok,t5045_ok,t5046_ok,t5047_ok]
  decide +kernel
end Pure11L72
