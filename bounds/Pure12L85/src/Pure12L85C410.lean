import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t185693 : CertTree := (.conflictDup 6 8 8 11)
theorem t185693_ok : checkTreeNode 12 85 13 [2,6,5,0,1,0,10,9,12,4,3] [] [] t185693 = true := by
  decide +kernel
def t185692 : CertTree := (.conflictDup 0 3 4 6)
theorem t185692_ok : checkTreeNode 12 85 13 [2,6,5,0,1,12,10,9,0,4,3] [] [] t185692 = true := by
  decide +kernel
def t185691 : CertTree := (.conflictDup 0 3 3 5)
theorem t185691_ok : checkTreeNode 12 85 13 [2,6,5,12,1,0,10,9,0,4,3] [] [] t185691 = true := by
  decide +kernel
def t185690 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t185690_ok : checkTreeNode 12 85 13 [2,6,5,0,1,0,10,9,0,4,3] [12] [] t185690 = true := by
  decide +kernel
def t185689 : CertTree := (.conflictDup 6 8 8 11)
theorem t185689_ok : checkTreeNode 12 85 13 [2,6,5,0,1,0,9,10,12,4,3] [] [] t185689 = true := by
  decide +kernel
def t185688 : CertTree := (.conflictDup 0 3 4 6)
theorem t185688_ok : checkTreeNode 12 85 13 [2,6,5,0,1,12,9,10,0,4,3] [] [] t185688 = true := by
  decide +kernel
def t185687 : CertTree := (.conflictDup 0 3 3 5)
theorem t185687_ok : checkTreeNode 12 85 13 [2,6,5,12,1,0,9,10,0,4,3] [] [] t185687 = true := by
  decide +kernel
def t185686 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t185686_ok : checkTreeNode 12 85 13 [2,6,5,0,1,0,9,10,0,4,3] [12] [] t185686 = true := by
  decide +kernel
def t185569 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t185569_ok : checkTreeNode 12 85 13 [2,4,0,9,1,0,7,12,5,8,3] [] [] t185569 = true := by
  decide +kernel
def t185568 : CertTree := (.conflictDup 4 6 8 10)
theorem t185568_ok : checkTreeNode 12 85 13 [2,4,0,9,1,12,7,0,5,8,3] [] [] t185568 = true := by
  decide +kernel
def t185567 : CertTree := (.conflictDup 1 3 8 11)
theorem t185567_ok : checkTreeNode 12 85 13 [2,4,12,9,1,0,7,0,5,8,3] [] [] t185567 = true := by
  decide +kernel
def t185566 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t185566_ok : checkTreeNode 12 85 13 [2,4,0,9,1,0,7,0,5,8,3] [12] [] t185566 = true := by
  decide +kernel
def t156872 : CertTree := (.branch false t185690 [(3,t185691),(5,t185692),(8,t185693)])
theorem t156872_ok : checkTreeNode 12 85 12 [2,6,5,0,1,0,10,9,0,4,3] [] [] t156872 = true := by
  dsimp only [t156872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185690_ok,t185691_ok,t185692_ok,t185693_ok]
  decide +kernel
def t156871 : CertTree := (.branch false t185686 [(3,t185687),(5,t185688),(8,t185689)])
theorem t156871_ok : checkTreeNode 12 85 12 [2,6,5,0,1,0,9,10,0,4,3] [] [] t156871 = true := by
  dsimp only [t156871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185686_ok,t185687_ok,t185688_ok,t185689_ok]
  decide +kernel
def t156784 : CertTree := (.conflictDup 6 8 8 11)
theorem t156784_ok : checkTreeNode 12 85 12 [2,4,0,0,1,8,11,7,5,10,3] [] [] t156784 = true := by
  decide +kernel
def t156783 : CertTree := (.conflictDup 3 5 7 9)
theorem t156783_ok : checkTreeNode 12 85 12 [2,4,0,11,1,8,0,7,5,10,3] [] [] t156783 = true := by
  decide +kernel
def t156782 : CertTree := (.conflictDup 1 3 8 10)
theorem t156782_ok : checkTreeNode 12 85 12 [2,4,11,0,1,8,0,7,5,10,3] [] [] t156782 = true := by
  decide +kernel
def t156781 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t156781_ok : checkTreeNode 12 85 12 [2,4,0,0,1,8,0,7,5,10,3] [11] [] t156781 = true := by
  decide +kernel
def t156780 : CertTree := (.branch false t185566 [(2,t185567),(5,t185568),(7,t185569)])
theorem t156780_ok : checkTreeNode 12 85 12 [2,4,0,9,1,0,7,0,5,8,3] [] [] t156780 = true := by
  dsimp only [t156780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185566_ok,t185567_ok,t185568_ok,t185569_ok]
  decide +kernel
def t156779 : CertTree := (.conflictDup 5 7 8 11)
theorem t156779_ok : checkTreeNode 12 85 12 [2,4,0,0,1,7,11,9,5,10,3] [] [] t156779 = true := by
  decide +kernel
def t156778 : CertTree := (.dual 9999 [(667,p 0xb92730939441c834618830c2),(166,p 0x990730839439c834618830c2)] [])
theorem t156778_ok : checkTreeNode 12 85 12 [2,4,0,11,1,7,0,9,5,10,3] [] [] t156778 = true := by
  decide +kernel
def t156777 : CertTree := (.conflictDup 1 3 8 10)
theorem t156777_ok : checkTreeNode 12 85 12 [2,4,11,0,1,7,0,9,5,10,3] [] [] t156777 = true := by
  decide +kernel
def t156776 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t156776_ok : checkTreeNode 12 85 12 [2,4,0,0,1,7,0,9,5,10,3] [11] [] t156776 = true := by
  decide +kernel
def t116903 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t116903_ok : checkTreeNode 12 85 11 [2,6,5,0,1,0,0,9,10,4,3] [] [] t116903 = true := by
  decide +kernel
def t116902 : CertTree := (.advance 1 3 t156872)
theorem t116902_ok : checkTreeNode 12 85 11 [2,6,5,0,1,0,10,9,0,4,3] [] [] t116902 = true := by
  dsimp only [t116902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156872_ok]
  decide +kernel
def t116901 : CertTree := (.conflictDup 1 3 4 6)
theorem t116901_ok : checkTreeNode 12 85 11 [2,6,5,0,1,10,0,9,0,4,3] [] [] t116901 = true := by
  decide +kernel
def t116900 : CertTree := (.conflictDup 1 3 3 5)
theorem t116900_ok : checkTreeNode 12 85 11 [2,6,5,10,1,0,0,9,0,4,3] [] [] t116900 = true := by
  decide +kernel
def t116899 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t116899_ok : checkTreeNode 12 85 11 [2,6,5,0,1,0,0,9,0,4,3] [10] [] t116899 = true := by
  decide +kernel
def t116898 : CertTree := (.dual 2 [(1,p 0x42103463142908)] [])
theorem t116898_ok : checkTreeNode 12 85 11 [2,6,5,0,1,0,9,0,10,4,3] [] [] t116898 = true := by
  decide +kernel
def t116897 : CertTree := (.advance 1 3 t156871)
theorem t116897_ok : checkTreeNode 12 85 11 [2,6,5,0,1,0,9,10,0,4,3] [] [] t116897 = true := by
  dsimp only [t116897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156871_ok]
  decide +kernel
def t116896 : CertTree := (.conflictDup 1 3 4 6)
theorem t116896_ok : checkTreeNode 12 85 11 [2,6,5,0,1,10,9,0,0,4,3] [] [] t116896 = true := by
  decide +kernel
def t116895 : CertTree := (.conflictDup 1 3 3 5)
theorem t116895_ok : checkTreeNode 12 85 11 [2,6,5,10,1,0,9,0,0,4,3] [] [] t116895 = true := by
  decide +kernel
def t116894 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t116894_ok : checkTreeNode 12 85 11 [2,6,5,0,1,0,9,0,0,4,3] [10] [] t116894 = true := by
  decide +kernel
def t116788 : CertTree := (.branch false t156781 [(2,t156782),(3,t156783),(6,t156784)])
theorem t116788_ok : checkTreeNode 12 85 11 [2,4,0,0,1,8,0,7,5,10,3] [] [] t116788 = true := by
  dsimp only [t116788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156781_ok,t156782_ok,t156783_ok,t156784_ok]
  decide +kernel
def t116787 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t116787_ok : checkTreeNode 12 85 11 [2,4,0,0,1,8,10,7,5,0,3] [] [] t116787 = true := by
  decide +kernel
def t116786 : CertTree := (.dual 9998 [(294,p 0xb96a48b520b94730a39441c83c618830c2),(294,p 0xb96a48b520a92730939439c834618830c2),(294,p 0x2e5a9244739839ca1c318818c2),(294,p 0x2e5a923c739839ca1c318818c2),(883,p 0xb52818c6),(882,p 0x5294)] [])
theorem t116786_ok : checkTreeNode 12 85 11 [2,4,0,10,1,8,0,7,5,0,3] [] [] t116786 = true := by
  decide +kernel
def t116785 : CertTree := (.dual 33 [(1,p 0xb96a48b520b92730939478c41862083102),(1,p 0xb96a48b520b92730939468c41852082902),(1,p 0xb96a48b520a92730939468c41852082902)] [])
theorem t116785_ok : checkTreeNode 12 85 11 [2,4,10,0,1,8,0,7,5,0,3] [] [] t116785 = true := by
  decide +kernel
def t116784 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t116784_ok : checkTreeNode 12 85 11 [2,4,0,0,1,8,0,7,5,0,3] [10] [] t116784 = true := by
  decide +kernel
def t116783 : CertTree := (.advance 9 11 t156780)
theorem t116783_ok : checkTreeNode 12 85 11 [2,4,0,9,1,0,7,0,5,8,3] [] [] t116783 = true := by
  dsimp only [t116783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156780_ok]
  decide +kernel
def t116782 : CertTree := (.branch false t156776 [(2,t156777),(3,t156778),(6,t156779)])
theorem t116782_ok : checkTreeNode 12 85 11 [2,4,0,0,1,7,0,9,5,10,3] [] [] t116782 = true := by
  dsimp only [t116782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156776_ok,t156777_ok,t156778_ok,t156779_ok]
  decide +kernel
def t116781 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t116781_ok : checkTreeNode 12 85 11 [2,4,0,0,1,7,10,9,5,0,3] [] [] t116781 = true := by
  decide +kernel
def t116780 : CertTree := (.dual 9998 [(294,p 0xb96a48b520b94730a39441c83c618830c2),(294,p 0xb96a48b520a92730939439c834618830c2),(294,p 0x2e5a9244739839ca1c318818c2),(294,p 0x2e5a923c739839ca1c318818c2),(883,p 0xb52818c6),(882,p 0x5294)] [])
theorem t116780_ok : checkTreeNode 12 85 11 [2,4,0,10,1,7,0,9,5,0,3] [] [] t116780 = true := by
  decide +kernel
def t116779 : CertTree := (.conflictDup 1 3 7 9)
theorem t116779_ok : checkTreeNode 12 85 11 [2,4,10,0,1,7,0,9,5,0,3] [] [] t116779 = true := by
  decide +kernel
def t116778 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t116778_ok : checkTreeNode 12 85 11 [2,4,0,0,1,7,0,9,5,0,3] [10] [] t116778 = true := by
  decide +kernel
def t77862 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t77862_ok : checkTreeNode 12 85 10 [2,0,5,0,1,0,8,6,9,4,3] [] [] t77862 = true := by
  decide +kernel
def t77861 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb94940b14830e1882),(3,p 0x1884)] [])
theorem t77861_ok : checkTreeNode 12 85 10 [2,0,5,0,1,9,8,6,0,4,3] [] [] t77861 = true := by
  decide +kernel
def t77860 : CertTree := (.conflictDup 2 4 6 8)
theorem t77860_ok : checkTreeNode 12 85 10 [2,0,5,9,1,0,8,6,0,4,3] [] [] t77860 = true := by
  decide +kernel
def t77859 : CertTree := (.conflictDup 1 3 6 8)
theorem t77859_ok : checkTreeNode 12 85 10 [2,9,5,0,1,0,8,6,0,4,3] [] [] t77859 = true := by
  decide +kernel
def t77858 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t77858_ok : checkTreeNode 12 85 10 [2,0,5,0,1,0,8,6,0,4,3] [9] [] t77858 = true := by
  decide +kernel
def t77857 : CertTree := (.conflictDup 1 3 8 10)
theorem t77857_ok : checkTreeNode 12 85 10 [2,8,5,0,1,0,0,6,9,4,3] [] [] t77857 = true := by
  decide +kernel
def t77856 : CertTree := (.conflictDup 0 3 6 8)
theorem t77856_ok : checkTreeNode 12 85 10 [2,8,5,0,1,0,9,6,0,4,3] [] [] t77856 = true := by
  decide +kernel
def t77855 : CertTree := (.conflictDup 0 2 4 6)
theorem t77855_ok : checkTreeNode 12 85 10 [2,8,5,0,1,9,0,6,0,4,3] [] [] t77855 = true := by
  decide +kernel
def t77854 : CertTree := (.conflictDup 0 2 3 5)
theorem t77854_ok : checkTreeNode 12 85 10 [2,8,5,9,1,0,0,6,0,4,3] [] [] t77854 = true := by
  decide +kernel
def t77853 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t77853_ok : checkTreeNode 12 85 10 [2,8,5,0,1,0,0,6,0,4,3] [9] [] t77853 = true := by
  decide +kernel
def t77852 : CertTree := (.dual 10003 [(357,p 0x990628d1483122082),(1072,p 0x88e628d1483122082),(357,p 0xd18c50a1082),(357,p 0xa1082)] [])
theorem t77852_ok : checkTreeNode 12 85 10 [2,0,5,0,1,0,6,8,9,4,3] [] [] t77852 = true := by
  decide +kernel
def t77851 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb94940b14830e1882),(3,p 0x1884)] [])
theorem t77851_ok : checkTreeNode 12 85 10 [2,0,5,0,1,9,6,8,0,4,3] [] [] t77851 = true := by
  decide +kernel
def t77850 : CertTree := (.conflictDup 2 4 6 8)
theorem t77850_ok : checkTreeNode 12 85 10 [2,0,5,9,1,0,6,8,0,4,3] [] [] t77850 = true := by
  decide +kernel
def t77849 : CertTree := (.conflictDup 1 3 6 8)
theorem t77849_ok : checkTreeNode 12 85 10 [2,9,5,0,1,0,6,8,0,4,3] [] [] t77849 = true := by
  decide +kernel
def t77848 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t77848_ok : checkTreeNode 12 85 10 [2,0,5,0,1,0,6,8,0,4,3] [9] [] t77848 = true := by
  decide +kernel
def t77847 : CertTree := (.conflictDup 1 3 8 10)
theorem t77847_ok : checkTreeNode 12 85 10 [2,8,5,0,1,0,6,0,9,4,3] [] [] t77847 = true := by
  decide +kernel
def t77846 : CertTree := (.conflictDup 0 3 6 8)
theorem t77846_ok : checkTreeNode 12 85 10 [2,8,5,0,1,0,6,9,0,4,3] [] [] t77846 = true := by
  decide +kernel
def t77845 : CertTree := (.conflictDup 0 3 5 7)
theorem t77845_ok : checkTreeNode 12 85 10 [2,8,5,0,1,9,6,0,0,4,3] [] [] t77845 = true := by
  decide +kernel
def t77844 : CertTree := (.conflictDup 0 2 3 5)
theorem t77844_ok : checkTreeNode 12 85 10 [2,8,5,9,1,0,6,0,0,4,3] [] [] t77844 = true := by
  decide +kernel
def t77843 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t77843_ok : checkTreeNode 12 85 10 [2,8,5,0,1,0,6,0,0,4,3] [9] [] t77843 = true := by
  decide +kernel
def t77842 : CertTree := (.conflictDup 0 3 8 10)
theorem t77842_ok : checkTreeNode 12 85 10 [2,6,5,0,1,0,0,0,9,4,3] [] [] t77842 = true := by
  decide +kernel
def t77841 : CertTree := (.branch false t116899 [(3,t116900),(5,t116901),(6,t116902),(8,t116903)])
theorem t77841_ok : checkTreeNode 12 85 10 [2,6,5,0,1,0,0,9,0,4,3] [] [] t77841 = true := by
  dsimp only [t77841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116899_ok,t116900_ok,t116901_ok,t116902_ok,t116903_ok]
  decide +kernel
def t77840 : CertTree := (.branch false t116894 [(3,t116895),(5,t116896),(7,t116897),(8,t116898)])
theorem t77840_ok : checkTreeNode 12 85 10 [2,6,5,0,1,0,9,0,0,4,3] [] [] t77840 = true := by
  dsimp only [t77840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116894_ok,t116895_ok,t116896_ok,t116897_ok,t116898_ok]
  decide +kernel
def t77839 : CertTree := (.dual 10000 [(714,p 0xbae990730839468c41852082902),(715,p 0x2e9a239cc1ce5162906),(2142,p 0x9a239ce)] [])
theorem t77839_ok : checkTreeNode 12 85 10 [2,6,5,0,1,9,0,0,0,4,3] [] [] t77839 = true := by
  decide +kernel
def t77838 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t77838_ok : checkTreeNode 12 85 10 [2,6,5,9,1,0,0,0,0,4,3] [] [] t77838 = true := by
  decide +kernel
def t77837 : CertTree := (.dual 48 [(2,p 0x175d74c831478c41852082902),(1,p 0x175d344731468a41842082102),(2,p 0x175d144731468841842082102),(3,p 0x174513c63142908),(1,p 0x113c63182108)] [])
theorem t77837_ok : checkTreeNode 12 85 10 [2,6,5,0,1,0,0,0,0,4,3] [9] [] t77837 = true := by
  decide +kernel
def t77761 : CertTree := (.dual 10000 [(625,p 0x890628f2c518828c2),(1250,p 0x78c628b1c318818c2),(208,p 0x68c628b1c318818c2),(417,p 0x3463142908)] [])
theorem t77761_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,8,9,5,7,3] [] [] t77761 = true := by
  decide +kernel
def t77760 : CertTree := (.conflictDup 4 6 9 11)
theorem t77760_ok : checkTreeNode 12 85 10 [2,4,0,0,1,9,8,0,5,7,3] [] [] t77760 = true := by
  decide +kernel
def t77759 : CertTree := (.conflictDup 3 5 9 11)
theorem t77759_ok : checkTreeNode 12 85 10 [2,4,0,9,1,0,8,0,5,7,3] [] [] t77759 = true := by
  decide +kernel
def t77758 : CertTree := (.conflictDup 0 3 8 11)
theorem t77758_ok : checkTreeNode 12 85 10 [2,4,9,0,1,0,8,0,5,7,3] [] [] t77758 = true := by
  decide +kernel
def t77757 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t77757_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,8,0,5,7,3] [9] [] t77757 = true := by
  decide +kernel
def t77756 : CertTree := (.branch false t116784 [(2,t116785),(3,t116786),(6,t116787),(9,t116788)])
theorem t77756_ok : checkTreeNode 12 85 10 [2,4,0,0,1,8,0,7,5,0,3] [] [] t77756 = true := by
  dsimp only [t77756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116784_ok,t116785_ok,t116786_ok,t116787_ok,t116788_ok]
  decide +kernel
def t77755 : CertTree := (.conflictDup 6 8 8 11)
theorem t77755_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,7,9,5,8,3] [] [] t77755 = true := by
  decide +kernel
def t77754 : CertTree := (.conflictDup 5 7 8 11)
theorem t77754_ok : checkTreeNode 12 85 10 [2,4,0,0,1,9,7,0,5,8,3] [] [] t77754 = true := by
  decide +kernel
def t77753 : CertTree := (.advance 3 5 t116783)
theorem t77753_ok : checkTreeNode 12 85 10 [2,4,0,9,1,0,7,0,5,8,3] [] [] t77753 = true := by
  dsimp only [t77753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116783_ok]
  decide +kernel
def t77752 : CertTree := (.conflictDup 1 3 8 10)
theorem t77752_ok : checkTreeNode 12 85 10 [2,4,9,0,1,0,7,0,5,8,3] [] [] t77752 = true := by
  decide +kernel
def t77751 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t77751_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,7,0,5,8,3] [9] [] t77751 = true := by
  decide +kernel
def t77750 : CertTree := (.conflictDup 1 3 9 11)
theorem t77750_ok : checkTreeNode 12 85 10 [2,4,8,0,1,0,7,0,5,9,3] [] [] t77750 = true := by
  decide +kernel
def t77749 : CertTree := (.conflictDup 0 3 7 9)
theorem t77749_ok : checkTreeNode 12 85 10 [2,4,8,0,1,0,7,9,5,0,3] [] [] t77749 = true := by
  decide +kernel
def t77748 : CertTree := (.dual 10002 [(417,p 0xb96a4972d0712830941478c41862082902),(1666,p 0x2e5a924c841c3108)] [])
theorem t77748_ok : checkTreeNode 12 85 10 [2,4,8,0,1,9,7,0,5,0,3] [] [] t77748 = true := by
  decide +kernel
def t77747 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t77747_ok : checkTreeNode 12 85 10 [2,4,8,9,1,0,7,0,5,0,3] [] [] t77747 = true := by
  decide +kernel
def t77746 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t77746_ok : checkTreeNode 12 85 10 [2,4,8,0,1,0,7,0,5,0,3] [9] [] t77746 = true := by
  decide +kernel
def t77745 : CertTree := (.dual 16 [(2,p 0x5511ce60e728d1c318818c2),(2,p 0x4cf1ce60e728d1c318818c2),(1,p 0x98e738b1c318818c2),(1,p 0x131ce71618c6)] [])
theorem t77745_ok : checkTreeNode 12 85 10 [2,4,0,0,1,7,0,0,5,9,3] [] [] t77745 = true := by
  decide +kernel
def t77744 : CertTree := (.branch false t116778 [(2,t116779),(3,t116780),(6,t116781),(9,t116782)])
theorem t77744_ok : checkTreeNode 12 85 10 [2,4,0,0,1,7,0,9,5,0,3] [] [] t77744 = true := by
  dsimp only [t77744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116778_ok,t116779_ok,t116780_ok,t116781_ok,t116782_ok]
  decide +kernel
def t77743 : CertTree := (.dual 10002 [(417,p 0x172d492e5a0e250612828f34618828c2),(1666,p 0x5cb524990838d1c318818c2)] [])
theorem t77743_ok : checkTreeNode 12 85 10 [2,4,0,0,1,7,9,0,5,0,3] [] [] t77743 = true := by
  decide +kernel
def t77742 : CertTree := (.dual 9998 [(294,p 0x172d492eb94730a39441c83c618830c2),(294,p 0x172d492ea92730939439c834618830c2),(294,p 0xb96a49344739839ca1c318818c2),(294,p 0xb96a4933c739839ca1c318818c2),(883,p 0x16a50842018c6),(882,p 0x5294)] [])
theorem t77742_ok : checkTreeNode 12 85 10 [2,4,0,9,1,7,0,0,5,0,3] [] [] t77742 = true := by
  decide +kernel
def t77741 : CertTree := (.dual 9999 [(588,p 0x172d492ea92730939478c41862083102),(1177,p 0x172d492678e73073942908)] [])
theorem t77741_ok : checkTreeNode 12 85 10 [2,4,9,0,1,7,0,0,5,0,3] [] [] t77741 = true := by
  decide +kernel
def t77740 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t77740_ok : checkTreeNode 12 85 10 [2,4,0,0,1,7,0,0,5,0,3] [9] [] t77740 = true := by
  decide +kernel
def t77739 : CertTree := (.dual 2 [(1,p 0x4a103463142908)] [])
theorem t77739_ok : checkTreeNode 12 85 10 [2,4,7,0,1,0,8,0,5,9,3] [] [] t77739 = true := by
  decide +kernel
def t77738 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c931468a41852082902)] [])
theorem t77738_ok : checkTreeNode 12 85 10 [2,4,7,0,1,0,8,9,5,0,3] [] [] t77738 = true := by
  decide +kernel
def t77737 : CertTree := (.dual 10001 [(577,p 0xb96a4972d0712830941478c41862083102),(192,p 0x2e5a924c941c2908),(962,p 0xb96a4894202908),(192,p 0xb96a4894202108)] [])
theorem t77737_ok : checkTreeNode 12 85 10 [2,4,7,0,1,9,8,0,5,0,3] [] [] t77737 = true := by
  decide +kernel
def t77736 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t77736_ok : checkTreeNode 12 85 10 [2,4,7,9,1,0,8,0,5,0,3] [] [] t77736 = true := by
  decide +kernel
def t77735 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t77735_ok : checkTreeNode 12 85 10 [2,4,7,0,1,0,8,0,5,0,3] [9] [] t77735 = true := by
  decide +kernel
def t42227 : CertTree := (.dual 10001 [(312,p 0x2e990628f1883162882),(313,p 0x2a890628d1883162882),(313,p 0x2278e628d14830e1882),(937,p 0x89e318a14840e1882)] [])
theorem t42227_ok : checkTreeNode 12 85 9 [2,0,5,0,1,0,0,6,8,4,3] [] [] t42227 = true := by
  decide +kernel
def t42226 : CertTree := (.branch false t77858 [(1,t77859),(3,t77860),(5,t77861),(8,t77862)])
theorem t42226_ok : checkTreeNode 12 85 9 [2,0,5,0,1,0,8,6,0,4,3] [] [] t42226 = true := by
  dsimp only [t42226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77858_ok,t77859_ok,t77860_ok,t77861_ok,t77862_ok]
  decide +kernel
def t42225 : CertTree := (.dual 25 [(1,p 0xb96941320e610728d1883162882),(3,p 0xb96941120e610728d14830e1882),(5,p 0x1084)] [])
theorem t42225_ok : checkTreeNode 12 85 9 [2,0,5,0,1,8,0,6,0,4,3] [] [] t42225 = true := by
  decide +kernel
def t42224 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t42224_ok : checkTreeNode 12 85 9 [2,0,5,8,1,0,0,6,0,4,3] [] [] t42224 = true := by
  decide +kernel
def t42223 : CertTree := (.branch false t77853 [(3,t77854),(5,t77855),(6,t77856),(8,t77857)])
theorem t42223_ok : checkTreeNode 12 85 9 [2,8,5,0,1,0,0,6,0,4,3] [] [] t42223 = true := by
  dsimp only [t42223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77853_ok,t77854_ok,t77855_ok,t77856_ok,t77857_ok]
  decide +kernel
def t42222 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t42222_ok : checkTreeNode 12 85 9 [2,0,5,0,1,0,0,6,0,4,3] [8] [] t42222 = true := by
  decide +kernel
def t42221 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t42221_ok : checkTreeNode 12 85 9 [2,0,5,0,1,0,6,0,8,4,3] [] [] t42221 = true := by
  decide +kernel
def t42220 : CertTree := (.branch false t77848 [(1,t77849),(3,t77850),(5,t77851),(8,t77852)])
theorem t42220_ok : checkTreeNode 12 85 9 [2,0,5,0,1,0,6,8,0,4,3] [] [] t42220 = true := by
  dsimp only [t42220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77848_ok,t77849_ok,t77850_ok,t77851_ok,t77852_ok]
  decide +kernel
def t42219 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0xba2420e14840e1882)] [])
theorem t42219_ok : checkTreeNode 12 85 9 [2,0,5,0,1,8,6,0,0,4,3] [] [] t42219 = true := by
  decide +kernel
def t42218 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t42218_ok : checkTreeNode 12 85 9 [2,0,5,8,1,0,6,0,0,4,3] [] [] t42218 = true := by
  decide +kernel
def t42217 : CertTree := (.branch false t77843 [(3,t77844),(5,t77845),(7,t77846),(8,t77847)])
theorem t42217_ok : checkTreeNode 12 85 9 [2,8,5,0,1,0,6,0,0,4,3] [] [] t42217 = true := by
  dsimp only [t42217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77843_ok,t77844_ok,t77845_ok,t77846_ok,t77847_ok]
  decide +kernel
def t42216 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t42216_ok : checkTreeNode 12 85 9 [2,0,5,0,1,0,6,0,0,4,3] [8] [] t42216 = true := by
  decide +kernel
def t42215 : CertTree := (.branch false t77837 [(3,t77838),(5,t77839),(6,t77840),(7,t77841),(8,t77842)])
theorem t42215_ok : checkTreeNode 12 85 9 [2,6,5,0,1,0,0,0,0,4,3] [] [] t42215 = true := by
  dsimp only [t42215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77837_ok,t77838_ok,t77839_ok,t77840_ok,t77841_ok,t77842_ok]
  decide +kernel
def t42163 : CertTree := (.dual 20 [(1,p 0x2e992628f2c518828c2),(3,p 0x2268c628b1c318818c2),(2,p 0x3cd18c51618c6)] [])
theorem t42163_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,0,8,5,7,3] [] [] t42163 = true := by
  decide +kernel
def t42162 : CertTree := (.branch false t77757 [(2,t77758),(3,t77759),(5,t77760),(7,t77761)])
theorem t42162_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,8,0,5,7,3] [] [] t42162 = true := by
  dsimp only [t42162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77757_ok,t77758_ok,t77759_ok,t77760_ok,t77761_ok]
  decide +kernel
def t42161 : CertTree := (.dual 16 [(2,p 0x5511ce60e728d1c318818c2),(2,p 0x4cf1ce60e728d1c318818c2),(1,p 0x98e738b1c318818c2),(1,p 0x131ce71618c6)] [])
theorem t42161_ok : checkTreeNode 12 85 9 [2,4,0,0,1,8,0,0,5,7,3] [] [] t42161 = true := by
  decide +kernel
def t42160 : CertTree := (.dual 9 [(1,p 0x5d33c731439882c518828c2),(3,p 0x89e318c)] [])
theorem t42160_ok : checkTreeNode 12 85 9 [2,4,0,8,1,0,0,0,5,7,3] [] [] t42160 = true := by
  decide +kernel
def t42159 : CertTree := (.conflictDup 1 3 8 10)
theorem t42159_ok : checkTreeNode 12 85 9 [2,4,8,0,1,0,0,0,5,7,3] [] [] t42159 = true := by
  decide +kernel
def t42158 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t42158_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,0,0,5,7,3] [8] [] t42158 = true := by
  decide +kernel
def t42157 : CertTree := (.dual 20 [(1,p 0x2e992628f2c518828c2),(3,p 0x2268c628b1c318818c2),(2,p 0x3cd18c51618c6)] [])
theorem t42157_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,0,7,5,8,3] [] [] t42157 = true := by
  decide +kernel
def t42156 : CertTree := (.dual 10002 [(93,p 0x172d4916a40b51c992628f34518828c2),(561,p 0x172d4916a40b51c990628f34518828c2),(94,p 0x172d4916a40b51c990628f2c518828c2),(327,p 0x5cb52478e628b1c318818c2),(514,p 0x5cb52468c628b1c318818c2),(93,p 0xb96a48d18c51618c6),(94,p 0x2e5292)] [])
theorem t42156_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,8,7,5,0,3] [] [] t42156 = true := by
  decide +kernel
def t42155 : CertTree := (.advance 4 6 t77756)
theorem t42155_ok : checkTreeNode 12 85 9 [2,4,0,0,1,8,0,7,5,0,3] [] [] t42155 = true := by
  dsimp only [t42155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77756_ok]
  decide +kernel
def t42154 : CertTree := (.dual 9999 [(833,p 0x172d4916a41544831439882c518828c2),(278,p 0x172d4916a41344731431882c518828c2),(833,p 0x5ca52479a318a)] [])
theorem t42154_ok : checkTreeNode 12 85 9 [2,4,0,8,1,0,0,7,5,0,3] [] [] t42154 = true := by
  decide +kernel
def t42153 : CertTree := (.conflictDup 1 3 7 9)
theorem t42153_ok : checkTreeNode 12 85 9 [2,4,8,0,1,0,0,7,5,0,3] [] [] t42153 = true := by
  decide +kernel
def t42152 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t42152_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,0,7,5,0,3] [8] [] t42152 = true := by
  decide +kernel
def t42151 : CertTree := (.branch false t77751 [(2,t77752),(3,t77753),(5,t77754),(7,t77755)])
theorem t42151_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,7,0,5,8,3] [] [] t42151 = true := by
  dsimp only [t42151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77751_ok,t77752_ok,t77753_ok,t77754_ok,t77755_ok]
  decide +kernel
def t42150 : CertTree := (.dual 10002 [(93,p 0x172d4916a40b51c992628f34518828c2),(561,p 0x172d4916a40b51c990628f34518828c2),(94,p 0x172d4916a40b51c990628f2c518828c2),(327,p 0x5cb52478e628b1c318818c2),(514,p 0x5cb52468c628b1c318818c2),(93,p 0xb96a48d18c51618c6),(94,p 0x2e5292)] [])
theorem t42150_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,7,8,5,0,3] [] [] t42150 = true := by
  decide +kernel
def t42149 : CertTree := (.dual 10006 [(455,p 0x172d492e5a0e2d061282913c718830c2),(909,p 0x5cb524990838b1c318818c2),(454,p 0xb96a48842058e18c4)] [])
theorem t42149_ok : checkTreeNode 12 85 9 [2,4,0,0,1,8,7,0,5,0,3] [] [] t42149 = true := by
  decide +kernel
def t42148 : CertTree := (.dual 20 [(1,p 0x172d492e5a0e4c9314398834618828c2),(1,p 0x172d492e4a0e44831439882c518828c2),(6,p 0x5294)] [])
theorem t42148_ok : checkTreeNode 12 85 9 [2,4,0,8,1,0,7,0,5,0,3] [] [] t42148 = true := by
  decide +kernel
def t42147 : CertTree := (.branch false t77746 [(3,t77747),(5,t77748),(7,t77749),(9,t77750)])
theorem t42147_ok : checkTreeNode 12 85 9 [2,4,8,0,1,0,7,0,5,0,3] [] [] t42147 = true := by
  dsimp only [t42147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77746_ok,t77747_ok,t77748_ok,t77749_ok,t77750_ok]
  decide +kernel
def t42146 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t42146_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,7,0,5,0,3] [8] [] t42146 = true := by
  decide +kernel
def t42145 : CertTree := (.branch false t77740 [(2,t77741),(3,t77742),(6,t77743),(7,t77744),(9,t77745)])
theorem t42145_ok : checkTreeNode 12 85 9 [2,4,0,0,1,7,0,0,5,0,3] [] [] t42145 = true := by
  dsimp only [t42145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77740_ok,t77741_ok,t77742_ok,t77743_ok,t77744_ok,t77745_ok]
  decide +kernel
def t42144 : CertTree := (.conflictDup 1 3 9 11)
theorem t42144_ok : checkTreeNode 12 85 9 [2,4,7,0,1,0,0,0,5,8,3] [] [] t42144 = true := by
  decide +kernel
def t42143 : CertTree := (.conflictDup 0 3 7 9)
theorem t42143_ok : checkTreeNode 12 85 9 [2,4,7,0,1,0,0,8,5,0,3] [] [] t42143 = true := by
  decide +kernel
def t42142 : CertTree := (.branch false t77735 [(3,t77736),(5,t77737),(7,t77738),(9,t77739)])
theorem t42142_ok : checkTreeNode 12 85 9 [2,4,7,0,1,0,8,0,5,0,3] [] [] t42142 = true := by
  dsimp only [t42142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77735_ok,t77736_ok,t77737_ok,t77738_ok,t77739_ok]
  decide +kernel
def t42141 : CertTree := (.dual 9998 [(508,p 0x172d492ea92730939478c41862083102),(170,p 0x172d492e990730839468c41852082902),(847,p 0x172d492678e73073942908),(678,p 0x1729492639ce)] [])
theorem t42141_ok : checkTreeNode 12 85 9 [2,4,7,0,1,8,0,0,5,0,3] [] [] t42141 = true := by
  decide +kernel
def t42140 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t42140_ok : checkTreeNode 12 85 9 [2,4,7,8,1,0,0,0,5,0,3] [] [] t42140 = true := by
  decide +kernel
def t42139 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t42139_ok : checkTreeNode 12 85 9 [2,4,7,0,1,0,0,0,5,0,3] [8] [] t42139 = true := by
  decide +kernel
def t21067 : CertTree := (.branch false t42222 [(1,t42223),(3,t42224),(5,t42225),(6,t42226),(8,t42227)])
theorem t21067_ok : checkTreeNode 12 85 8 [2,0,5,0,1,0,0,6,0,4,3] [] [] t21067 = true := by
  dsimp only [t21067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42222_ok,t42223_ok,t42224_ok,t42225_ok,t42226_ok,t42227_ok]
  decide +kernel
def t21066 : CertTree := (.branch false t42216 [(1,t42217),(3,t42218),(5,t42219),(7,t42220),(8,t42221)])
theorem t21066_ok : checkTreeNode 12 85 8 [2,0,5,0,1,0,6,0,0,4,3] [] [] t21066 = true := by
  dsimp only [t21066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42216_ok,t42217_ok,t42218_ok,t42219_ok,t42220_ok,t42221_ok]
  decide +kernel
def t21065 : CertTree := (.advance 0 2 t42215)
theorem t21065_ok : checkTreeNode 12 85 8 [2,6,5,0,1,0,0,0,0,4,3] [] [] t21065 = true := by
  dsimp only [t21065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42215_ok]
  decide +kernel
def t20948 : CertTree := (.branch false t42158 [(2,t42159),(3,t42160),(5,t42161),(6,t42162),(7,t42163)])
theorem t20948_ok : checkTreeNode 12 85 8 [2,4,0,0,1,0,0,0,5,7,3] [] [] t20948 = true := by
  dsimp only [t20948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42158_ok,t42159_ok,t42160_ok,t42161_ok,t42162_ok,t42163_ok]
  decide +kernel
def t20947 : CertTree := (.branch false t42152 [(2,t42153),(3,t42154),(5,t42155),(6,t42156),(9,t42157)])
theorem t20947_ok : checkTreeNode 12 85 8 [2,4,0,0,1,0,0,7,5,0,3] [] [] t20947 = true := by
  dsimp only [t20947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42152_ok,t42153_ok,t42154_ok,t42155_ok,t42156_ok,t42157_ok]
  decide +kernel
def t20946 : CertTree := (.branch false t42146 [(2,t42147),(3,t42148),(5,t42149),(7,t42150),(9,t42151)])
theorem t20946_ok : checkTreeNode 12 85 8 [2,4,0,0,1,0,7,0,5,0,3] [] [] t20946 = true := by
  dsimp only [t20946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42146_ok,t42147_ok,t42148_ok,t42149_ok,t42150_ok,t42151_ok]
  decide +kernel
def t20945 : CertTree := (.advance 4 6 t42145)
theorem t20945_ok : checkTreeNode 12 85 8 [2,4,0,0,1,7,0,0,5,0,3] [] [] t20945 = true := by
  dsimp only [t20945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42145_ok]
  decide +kernel
def t20944 : CertTree := (.dual 10003 [(577,p 0x2e5a925d74c8314398834518828c2),(449,p 0x2e5a925d33c731439882c518828c2),(192,p 0x2e5a924cf34631418c6),(577,p 0x1729492279a318a),(192,p 0xa52839ce)] [])
theorem t20944_ok : checkTreeNode 12 85 8 [2,4,0,7,1,0,0,0,5,0,3] [] [] t20944 = true := by
  decide +kernel
def t20943 : CertTree := (.branch false t42139 [(3,t42140),(5,t42141),(6,t42142),(7,t42143),(9,t42144)])
theorem t20943_ok : checkTreeNode 12 85 8 [2,4,7,0,1,0,0,0,5,0,3] [] [] t20943 = true := by
  dsimp only [t20943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42139_ok,t42140_ok,t42141_ok,t42142_ok,t42143_ok,t42144_ok]
  decide +kernel
def t20942 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t20942_ok : checkTreeNode 12 85 8 [2,4,0,0,1,0,0,0,5,0,3] [7] [] t20942 = true := by
  decide +kernel
def t9996 : CertTree := (.dual 10001 [(71,p 0xba278e628d1883162882),(429,p 0xba278e628d14830e1882),(1214,p 0xba278e628b14830e1882),(286,p 0x9a278e628b14830e1882),(143,p 0x99e78e628b14830e1882),(286,p 0x2279e318a14840e1882)] [])
theorem t9996_ok : checkTreeNode 12 85 7 [2,0,5,0,1,0,0,0,6,4,3] [] [] t9996 = true := by
  decide +kernel
def t9995 : CertTree := (.advance 9 11 t21067)
theorem t9995_ok : checkTreeNode 12 85 7 [2,0,5,0,1,0,0,6,0,4,3] [] [] t9995 = true := by
  dsimp only [t9995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21067_ok]
  decide +kernel
def t9994 : CertTree := (.advance 9 11 t21066)
theorem t9994_ok : checkTreeNode 12 85 7 [2,0,5,0,1,0,6,0,0,4,3] [] [] t9994 = true := by
  dsimp only [t9994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21066_ok]
  decide +kernel
def t9993 : CertTree := (.conflictDup 4 6 9 11)
theorem t9993_ok : checkTreeNode 12 85 7 [2,0,5,0,1,6,0,0,0,4,3] [] [] t9993 = true := by
  decide +kernel
def t9992 : CertTree := (.conflictDup 3 5 9 11)
theorem t9992_ok : checkTreeNode 12 85 7 [2,0,5,6,1,0,0,0,0,4,3] [] [] t9992 = true := by
  decide +kernel
def t9991 : CertTree := (.advance 9 11 t21065)
theorem t9991_ok : checkTreeNode 12 85 7 [2,6,5,0,1,0,0,0,0,4,3] [] [] t9991 = true := by
  dsimp only [t9991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21065_ok]
  decide +kernel
def t9990 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t9990_ok : checkTreeNode 12 85 7 [2,0,5,0,1,0,0,0,0,4,3] [6] [] t9990 = true := by
  decide +kernel
def t9883 : CertTree := (.branch false t20942 [(2,t20943),(3,t20944),(5,t20945),(6,t20946),(7,t20947),(9,t20948)])
theorem t9883_ok : checkTreeNode 12 85 7 [2,4,0,0,1,0,0,0,5,0,3] [] [] t9883 = true := by
  dsimp only [t9883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20942_ok,t20943_ok,t20944_ok,t20945_ok,t20946_ok,t20947_ok,t20948_ok]
  decide +kernel
def t4015 : CertTree := (.dual 10 [(1,p 0x2ebaa89062873106962882),(1,p 0x1544f18c60a1082)] [])
theorem t4015_ok : checkTreeNode 12 85 6 [2,0,0,5,1,0,0,0,0,4,3] [] [] t4015 = true := by
  decide +kernel
def t4014 : CertTree := (.branch false t9990 [(1,t9991),(3,t9992),(5,t9993),(6,t9994),(7,t9995),(8,t9996)])
theorem t4014_ok : checkTreeNode 12 85 6 [2,0,5,0,1,0,0,0,0,4,3] [] [] t4014 = true := by
  dsimp only [t4014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9990_ok,t9991_ok,t9992_ok,t9993_ok,t9994_ok,t9995_ok,t9996_ok]
  decide +kernel
def t4013 : CertTree := (.conflictDup 0 2 9 11)
theorem t4013_ok : checkTreeNode 12 85 6 [2,5,0,0,1,0,0,0,0,4,3] [] [] t4013 = true := by
  decide +kernel
def t4012 : CertTree := (.dual 48 [(2,p 0x5d75d320c51e6962882),(1,p 0x5d74d11cc51a5922082),(2,p 0x5d74511cc51a4922082),(3,p 0x5d144f18c51638e1882),(1,p 0x89e318c10840a1082)] [])
theorem t4012_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,0,0,0,4,3] [5] [] t4012 = true := by
  decide +kernel
def t3978 : CertTree := (.advance 0 2 t9883)
theorem t3978_ok : checkTreeNode 12 85 6 [2,4,0,0,1,0,0,0,5,0,3] [] [] t3978 = true := by
  dsimp only [t3978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9883_ok]
  decide +kernel
end Pure12L85
