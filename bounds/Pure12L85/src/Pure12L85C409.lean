import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t185565 : CertTree := (.conflictDup 4 7 8 11)
theorem t185565_ok : checkTreeNode 12 85 13 [2,4,0,0,1,8,12,5,11,7,3] [] [] t185565 = true := by
  decide +kernel
def t185564 : CertTree := (.conflictDup 3 6 8 11)
theorem t185564_ok : checkTreeNode 12 85 13 [2,4,0,12,1,8,0,5,11,7,3] [] [] t185564 = true := by
  decide +kernel
def t185563 : CertTree := (.conflictDup 0 3 8 10)
theorem t185563_ok : checkTreeNode 12 85 13 [2,4,12,0,1,8,0,5,11,7,3] [] [] t185563 = true := by
  decide +kernel
def t185562 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t185562_ok : checkTreeNode 12 85 13 [2,4,0,0,1,8,0,5,11,7,3] [12] [] t185562 = true := by
  decide +kernel
def t185561 : CertTree := (.conflictDup 5 7 8 10)
theorem t185561_ok : checkTreeNode 12 85 13 [2,4,0,0,1,8,11,5,12,7,3] [] [] t185561 = true := by
  decide +kernel
def t185560 : CertTree := (.dual 9997 [(833,p 0x172d281693894984a4a34618830c2),(834,p 0x4a52)] [])
theorem t185560_ok : checkTreeNode 12 85 13 [2,4,0,12,1,8,11,5,0,7,3] [] [] t185560 = true := by
  decide +kernel
def t185559 : CertTree := (.conflictDup 1 3 6 8)
theorem t185559_ok : checkTreeNode 12 85 13 [2,4,12,0,1,8,11,5,0,7,3] [] [] t185559 = true := by
  decide +kernel
def t185558 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185558_ok : checkTreeNode 12 85 13 [2,4,0,0,1,8,11,5,0,7,3] [12] [] t185558 = true := by
  decide +kernel
def t185557 : CertTree := (.conflictDup 0 3 7 9)
theorem t185557_ok : checkTreeNode 12 85 13 [2,4,11,0,1,8,0,5,12,7,3] [] [] t185557 = true := by
  decide +kernel
def t185556 : CertTree := (.conflictDup 0 3 6 8)
theorem t185556_ok : checkTreeNode 12 85 13 [2,4,11,0,1,8,12,5,0,7,3] [] [] t185556 = true := by
  decide +kernel
def t185555 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t185555_ok : checkTreeNode 12 85 13 [2,4,11,12,1,8,0,5,0,7,3] [] [] t185555 = true := by
  decide +kernel
def t185554 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185554_ok : checkTreeNode 12 85 13 [2,4,11,0,1,8,0,5,0,7,3] [12] [] t185554 = true := by
  decide +kernel
def t185553 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t185553_ok : checkTreeNode 12 85 13 [2,4,0,9,1,0,5,12,7,8,3] [] [] t185553 = true := by
  decide +kernel
def t185552 : CertTree := (.conflictDup 4 7 8 11)
theorem t185552_ok : checkTreeNode 12 85 13 [2,4,0,9,1,12,5,0,7,8,3] [] [] t185552 = true := by
  decide +kernel
def t185551 : CertTree := (.conflictDup 0 3 8 11)
theorem t185551_ok : checkTreeNode 12 85 13 [2,4,12,9,1,0,5,0,7,8,3] [] [] t185551 = true := by
  decide +kernel
def t185550 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t185550_ok : checkTreeNode 12 85 13 [2,4,0,9,1,0,5,0,7,8,3] [12] [] t185550 = true := by
  decide +kernel
def t156775 : CertTree := (.branch false t185562 [(2,t185563),(3,t185564),(6,t185565)])
theorem t156775_ok : checkTreeNode 12 85 12 [2,4,0,0,1,8,0,5,11,7,3] [] [] t156775 = true := by
  dsimp only [t156775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185562_ok,t185563_ok,t185564_ok,t185565_ok]
  decide +kernel
def t156774 : CertTree := (.branch false t185558 [(2,t185559),(3,t185560),(8,t185561)])
theorem t156774_ok : checkTreeNode 12 85 12 [2,4,0,0,1,8,11,5,0,7,3] [] [] t156774 = true := by
  dsimp only [t156774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185558_ok,t185559_ok,t185560_ok,t185561_ok]
  decide +kernel
def t156773 : CertTree := (.dual 9999 [(667,p 0x5cb4a0b92730939441c834618830c2),(166,p 0x5cb4a0990730839439c834618830c2)] [])
theorem t156773_ok : checkTreeNode 12 85 12 [2,4,0,11,1,8,0,5,0,7,3] [] [] t156773 = true := by
  decide +kernel
def t156772 : CertTree := (.branch false t185554 [(3,t185555),(6,t185556),(8,t185557)])
theorem t156772_ok : checkTreeNode 12 85 12 [2,4,11,0,1,8,0,5,0,7,3] [] [] t156772 = true := by
  dsimp only [t156772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185554_ok,t185555_ok,t185556_ok,t185557_ok]
  decide +kernel
def t156771 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t156771_ok : checkTreeNode 12 85 12 [2,4,0,0,1,8,0,5,0,7,3] [11] [] t156771 = true := by
  decide +kernel
def t156770 : CertTree := (.conflictDup 4 7 8 11)
theorem t156770_ok : checkTreeNode 12 85 12 [2,4,0,0,1,8,11,5,7,10,3] [] [] t156770 = true := by
  decide +kernel
def t156769 : CertTree := (.conflictDup 3 6 8 11)
theorem t156769_ok : checkTreeNode 12 85 12 [2,4,0,11,1,8,0,5,7,10,3] [] [] t156769 = true := by
  decide +kernel
def t156768 : CertTree := (.conflictDup 0 3 8 10)
theorem t156768_ok : checkTreeNode 12 85 12 [2,4,11,0,1,8,0,5,7,10,3] [] [] t156768 = true := by
  decide +kernel
def t156767 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t156767_ok : checkTreeNode 12 85 12 [2,4,0,0,1,8,0,5,7,10,3] [11] [] t156767 = true := by
  decide +kernel
def t156766 : CertTree := (.conflictDup 4 7 8 10)
theorem t156766_ok : checkTreeNode 12 85 12 [2,4,0,0,1,7,11,5,10,9,3] [] [] t156766 = true := by
  decide +kernel
def t156765 : CertTree := (.conflictDup 3 5 9 11)
theorem t156765_ok : checkTreeNode 12 85 12 [2,4,0,11,1,7,0,5,10,9,3] [] [] t156765 = true := by
  decide +kernel
def t156764 : CertTree := (.conflictDup 1 3 7 9)
theorem t156764_ok : checkTreeNode 12 85 12 [2,4,11,0,1,7,0,5,10,9,3] [] [] t156764 = true := by
  decide +kernel
def t156763 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t156763_ok : checkTreeNode 12 85 12 [2,4,0,0,1,7,0,5,10,9,3] [11] [] t156763 = true := by
  decide +kernel
def t156762 : CertTree := (.conflictDup 0 3 7 9)
theorem t156762_ok : checkTreeNode 12 85 12 [2,4,10,0,1,7,0,5,11,9,3] [] [] t156762 = true := by
  decide +kernel
def t156761 : CertTree := (.conflictDup 0 3 6 8)
theorem t156761_ok : checkTreeNode 12 85 12 [2,4,10,0,1,7,11,5,0,9,3] [] [] t156761 = true := by
  decide +kernel
def t156760 : CertTree := (.conflictDup 3 5 9 11)
theorem t156760_ok : checkTreeNode 12 85 12 [2,4,10,11,1,7,0,5,0,9,3] [] [] t156760 = true := by
  decide +kernel
def t156759 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t156759_ok : checkTreeNode 12 85 12 [2,4,10,0,1,7,0,5,0,9,3] [11] [] t156759 = true := by
  decide +kernel
def t156758 : CertTree := (.conflictDup 6 8 8 10)
theorem t156758_ok : checkTreeNode 12 85 12 [2,4,8,0,1,0,5,11,9,7,3] [] [] t156758 = true := by
  decide +kernel
def t156757 : CertTree := (.conflictDup 5 7 8 10)
theorem t156757_ok : checkTreeNode 12 85 12 [2,4,8,0,1,11,5,0,9,7,3] [] [] t156757 = true := by
  decide +kernel
def t156756 : CertTree := (.conflictDup 2 4 8 11)
theorem t156756_ok : checkTreeNode 12 85 12 [2,4,8,11,1,0,5,0,9,7,3] [] [] t156756 = true := by
  decide +kernel
def t156755 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t156755_ok : checkTreeNode 12 85 12 [2,4,8,0,1,0,5,0,9,7,3] [11] [] t156755 = true := by
  decide +kernel
def t156754 : CertTree := (.branch false t185550 [(2,t185551),(5,t185552),(7,t185553)])
theorem t156754_ok : checkTreeNode 12 85 12 [2,4,0,9,1,0,5,0,7,8,3] [] [] t156754 = true := by
  dsimp only [t156754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185550_ok,t185551_ok,t185552_ok,t185553_ok]
  decide +kernel
def t116777 : CertTree := (.branch false t156771 [(2,t156772),(3,t156773),(6,t156774),(8,t156775)])
theorem t116777_ok : checkTreeNode 12 85 11 [2,4,0,0,1,8,0,5,0,7,3] [] [] t116777 = true := by
  dsimp only [t116777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156771_ok,t156772_ok,t156773_ok,t156774_ok,t156775_ok]
  decide +kernel
def t116776 : CertTree := (.branch false t156767 [(2,t156768),(3,t156769),(6,t156770)])
theorem t116776_ok : checkTreeNode 12 85 11 [2,4,0,0,1,8,0,5,7,10,3] [] [] t116776 = true := by
  dsimp only [t116776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156767_ok,t156768_ok,t156769_ok,t156770_ok]
  decide +kernel
def t116775 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t116775_ok : checkTreeNode 12 85 11 [2,4,0,0,1,8,10,5,7,0,3] [] [] t116775 = true := by
  decide +kernel
def t116774 : CertTree := (.dual 9998 [(294,p 0xb96a48b520b94730a39441c83c618830c2),(294,p 0xb96a48b520a92730939439c834618830c2),(294,p 0x2e5a9244739839ca1c318818c2),(294,p 0x2e5a923c739839ca1c318818c2),(883,p 0xb52818c6),(882,p 0x5294)] [])
theorem t116774_ok : checkTreeNode 12 85 11 [2,4,0,10,1,8,0,5,7,0,3] [] [] t116774 = true := by
  decide +kernel
def t116773 : CertTree := (.dual 33 [(1,p 0xb96a48b520b92730939478c41862083102),(1,p 0xb96a48b520b92730939468c41852082902),(1,p 0xb96a48b520a92730939468c41852082902)] [])
theorem t116773_ok : checkTreeNode 12 85 11 [2,4,10,0,1,8,0,5,7,0,3] [] [] t116773 = true := by
  decide +kernel
def t116772 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t116772_ok : checkTreeNode 12 85 11 [2,4,0,0,1,8,0,5,7,0,3] [10] [] t116772 = true := by
  decide +kernel
def t116771 : CertTree := (.conflictDup 0 3 7 9)
theorem t116771_ok : checkTreeNode 12 85 11 [2,4,9,0,1,0,7,5,10,8,3] [] [] t116771 = true := by
  decide +kernel
def t116770 : CertTree := (.conflictDup 4 6 9 11)
theorem t116770_ok : checkTreeNode 12 85 11 [2,4,9,0,1,10,7,5,0,8,3] [] [] t116770 = true := by
  decide +kernel
def t116769 : CertTree := (.conflictDup 3 5 9 11)
theorem t116769_ok : checkTreeNode 12 85 11 [2,4,9,10,1,0,7,5,0,8,3] [] [] t116769 = true := by
  decide +kernel
def t116768 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t116768_ok : checkTreeNode 12 85 11 [2,4,9,0,1,0,7,5,0,8,3] [10] [] t116768 = true := by
  decide +kernel
def t116767 : CertTree := (.branch false t156763 [(2,t156764),(3,t156765),(6,t156766)])
theorem t116767_ok : checkTreeNode 12 85 11 [2,4,0,0,1,7,0,5,10,9,3] [] [] t116767 = true := by
  dsimp only [t116767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156763_ok,t156764_ok,t156765_ok,t156766_ok]
  decide +kernel
def t116766 : CertTree := (.dual 9997 [(294,p 0x5cb4a05a4e29261492913c618830c2),(294,p 0x5cb4a0524e252612928f34618830c2),(588,p 0xb92940d1c318818c2),(883,p 0x94a418c6)] [])
theorem t116766_ok : checkTreeNode 12 85 11 [2,4,0,0,1,7,10,5,0,9,3] [] [] t116766 = true := by
  decide +kernel
def t116765 : CertTree := (.dual 20 [(1,p 0x5cb4a0b92730939441c834618830c2),(1,p 0x2e5a504c839841ca2c518820c2)] [])
theorem t116765_ok : checkTreeNode 12 85 11 [2,4,0,10,1,7,0,5,0,9,3] [] [] t116765 = true := by
  decide +kernel
def t116764 : CertTree := (.branch false t156759 [(3,t156760),(6,t156761),(8,t156762)])
theorem t116764_ok : checkTreeNode 12 85 11 [2,4,10,0,1,7,0,5,0,9,3] [] [] t116764 = true := by
  dsimp only [t116764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156759_ok,t156760_ok,t156761_ok,t156762_ok]
  decide +kernel
def t116763 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t116763_ok : checkTreeNode 12 85 11 [2,4,0,0,1,7,0,5,0,9,3] [10] [] t116763 = true := by
  decide +kernel
def t116762 : CertTree := (.branch false t156755 [(3,t156756),(5,t156757),(7,t156758)])
theorem t116762_ok : checkTreeNode 12 85 11 [2,4,8,0,1,0,5,0,9,7,3] [] [] t116762 = true := by
  dsimp only [t116762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156755_ok,t156756_ok,t156757_ok,t156758_ok]
  decide +kernel
def t116761 : CertTree := (.advance 9 11 t156754)
theorem t116761_ok : checkTreeNode 12 85 11 [2,4,0,9,1,0,5,0,7,8,3] [] [] t116761 = true := by
  dsimp only [t116761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156754_ok]
  decide +kernel
def t116760 : CertTree := (.dual 11 [(1,p 0x44831468a41852082902),(1,p 0x3c73142908)] [])
theorem t116760_ok : checkTreeNode 12 85 11 [2,4,9,0,1,0,5,7,10,8,3] [] [] t116760 = true := by
  decide +kernel
def t116759 : CertTree := (.conflictDup 4 6 9 11)
theorem t116759_ok : checkTreeNode 12 85 11 [2,4,9,0,1,10,5,7,0,8,3] [] [] t116759 = true := by
  decide +kernel
def t116758 : CertTree := (.conflictDup 3 5 9 11)
theorem t116758_ok : checkTreeNode 12 85 11 [2,4,9,10,1,0,5,7,0,8,3] [] [] t116758 = true := by
  decide +kernel
def t116757 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t116757_ok : checkTreeNode 12 85 11 [2,4,9,0,1,0,5,7,0,8,3] [10] [] t116757 = true := by
  decide +kernel
def t116756 : CertTree := (.dual 11 [(1,p 0x44831468a41852082902),(1,p 0x3c73142908)] [])
theorem t116756_ok : checkTreeNode 12 85 11 [2,4,7,0,1,0,5,10,8,9,3] [] [] t116756 = true := by
  decide +kernel
def t116755 : CertTree := (.conflictDup 1 3 4 6)
theorem t116755_ok : checkTreeNode 12 85 11 [2,4,7,0,1,10,5,0,8,9,3] [] [] t116755 = true := by
  decide +kernel
def t116754 : CertTree := (.conflictDup 2 4 8 10)
theorem t116754_ok : checkTreeNode 12 85 11 [2,4,7,10,1,0,5,0,8,9,3] [] [] t116754 = true := by
  decide +kernel
def t116753 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t116753_ok : checkTreeNode 12 85 11 [2,4,7,0,1,0,5,0,8,9,3] [10] [] t116753 = true := by
  decide +kernel
def t77734 : CertTree := (.dual 10000 [(625,p 0x890628f2c518828c2),(1250,p 0x78c628b1c318818c2),(208,p 0x68c628b1c318818c2),(417,p 0x3463142908)] [])
theorem t77734_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,9,5,8,7,3] [] [] t77734 = true := by
  decide +kernel
def t77733 : CertTree := (.conflictDup 4 6 9 11)
theorem t77733_ok : checkTreeNode 12 85 10 [2,4,0,0,1,9,0,5,8,7,3] [] [] t77733 = true := by
  decide +kernel
def t77732 : CertTree := (.conflictDup 3 5 9 11)
theorem t77732_ok : checkTreeNode 12 85 10 [2,4,0,9,1,0,0,5,8,7,3] [] [] t77732 = true := by
  decide +kernel
def t77731 : CertTree := (.conflictDup 0 3 8 10)
theorem t77731_ok : checkTreeNode 12 85 10 [2,4,9,0,1,0,0,5,8,7,3] [] [] t77731 = true := by
  decide +kernel
def t77730 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t77730_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,0,5,8,7,3] [9] [] t77730 = true := by
  decide +kernel
def t77729 : CertTree := (.dual 10 [(1,p 0x992628f2c518828c2)] [])
theorem t77729_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,8,5,9,7,3] [] [] t77729 = true := by
  decide +kernel
def t77728 : CertTree := (.conflictDup 4 6 9 11)
theorem t77728_ok : checkTreeNode 12 85 10 [2,4,0,0,1,9,8,5,0,7,3] [] [] t77728 = true := by
  decide +kernel
def t77727 : CertTree := (.conflictDup 3 5 9 11)
theorem t77727_ok : checkTreeNode 12 85 10 [2,4,0,9,1,0,8,5,0,7,3] [] [] t77727 = true := by
  decide +kernel
def t77726 : CertTree := (.conflictDup 1 3 6 8)
theorem t77726_ok : checkTreeNode 12 85 10 [2,4,9,0,1,0,8,5,0,7,3] [] [] t77726 = true := by
  decide +kernel
def t77725 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t77725_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,8,5,0,7,3] [9] [] t77725 = true := by
  decide +kernel
def t77724 : CertTree := (.advance 9 11 t116777)
theorem t77724_ok : checkTreeNode 12 85 10 [2,4,0,0,1,8,0,5,0,7,3] [] [] t77724 = true := by
  dsimp only [t77724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116777_ok]
  decide +kernel
def t77723 : CertTree := (.conflictDup 0 3 7 9)
theorem t77723_ok : checkTreeNode 12 85 10 [2,4,8,0,1,0,0,5,9,7,3] [] [] t77723 = true := by
  decide +kernel
def t77722 : CertTree := (.conflictDup 0 3 6 8)
theorem t77722_ok : checkTreeNode 12 85 10 [2,4,8,0,1,0,9,5,0,7,3] [] [] t77722 = true := by
  decide +kernel
def t77721 : CertTree := (.conflictDup 4 6 9 11)
theorem t77721_ok : checkTreeNode 12 85 10 [2,4,8,0,1,9,0,5,0,7,3] [] [] t77721 = true := by
  decide +kernel
def t77720 : CertTree := (.conflictDup 3 5 9 11)
theorem t77720_ok : checkTreeNode 12 85 10 [2,4,8,9,1,0,0,5,0,7,3] [] [] t77720 = true := by
  decide +kernel
def t77719 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t77719_ok : checkTreeNode 12 85 10 [2,4,8,0,1,0,0,5,0,7,3] [9] [] t77719 = true := by
  decide +kernel
def t77718 : CertTree := (.dual 10000 [(625,p 0x890628f2c518828c2),(1250,p 0x78c628b1c318818c2),(208,p 0x68c628b1c318818c2),(417,p 0x3463142908)] [])
theorem t77718_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,9,5,7,8,3] [] [] t77718 = true := by
  decide +kernel
def t77717 : CertTree := (.dual 9 [(1,p 0x131ce60e728d1c318818c2),(2,p 0x10738d1c318818c2)] [])
theorem t77717_ok : checkTreeNode 12 85 10 [2,4,0,0,1,9,0,5,7,8,3] [] [] t77717 = true := by
  decide +kernel
def t77716 : CertTree := (.dual 10 [(1,p 0x1544831431882c518828c2),(1,p 0xf34631418c6),(1,p 0x1e318c)] [])
theorem t77716_ok : checkTreeNode 12 85 10 [2,4,0,9,1,0,0,5,7,8,3] [] [] t77716 = true := by
  decide +kernel
def t77715 : CertTree := (.conflictDup 0 3 8 10)
theorem t77715_ok : checkTreeNode 12 85 10 [2,4,9,0,1,0,0,5,7,8,3] [] [] t77715 = true := by
  decide +kernel
def t77714 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t77714_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,0,5,7,8,3] [9] [] t77714 = true := by
  decide +kernel
def t77713 : CertTree := (.branch false t116772 [(2,t116773),(3,t116774),(6,t116775),(9,t116776)])
theorem t77713_ok : checkTreeNode 12 85 10 [2,4,0,0,1,8,0,5,7,0,3] [] [] t77713 = true := by
  dsimp only [t77713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116772_ok,t116773_ok,t116774_ok,t116775_ok,t116776_ok]
  decide +kernel
def t77712 : CertTree := (.dual 10 [(1,p 0x992628f2c518828c2)] [])
theorem t77712_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,7,5,9,8,3] [] [] t77712 = true := by
  decide +kernel
def t77711 : CertTree := (.dual 9994 [(169,p 0x5cb4a05a4e2d261692913c718830c2),(170,p 0x5cb4a05a4e29261492913c718830c2),(169,p 0x5cb4a05a4e29261492913c618830c2),(1017,p 0x16948b1c318818c2)] [])
theorem t77711_ok : checkTreeNode 12 85 10 [2,4,0,0,1,9,7,5,0,8,3] [] [] t77711 = true := by
  decide +kernel
def t77710 : CertTree := (.dual 10002 [(968,p 0x5cb4a05a4e448314398834518828c2),(322,p 0x2a4a5034631418c6),(323,p 0x25291a318a)] [])
theorem t77710_ok : checkTreeNode 12 85 10 [2,4,0,9,1,0,7,5,0,8,3] [] [] t77710 = true := by
  decide +kernel
def t77709 : CertTree := (.branch false t116768 [(3,t116769),(5,t116770),(8,t116771)])
theorem t77709_ok : checkTreeNode 12 85 10 [2,4,9,0,1,0,7,5,0,8,3] [] [] t77709 = true := by
  dsimp only [t77709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116768_ok,t116769_ok,t116770_ok,t116771_ok]
  decide +kernel
def t77708 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t77708_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,7,5,0,8,3] [9] [] t77708 = true := by
  decide +kernel
def t77707 : CertTree := (.branch false t116763 [(2,t116764),(3,t116765),(6,t116766),(8,t116767)])
theorem t77707_ok : checkTreeNode 12 85 10 [2,4,0,0,1,7,0,5,0,9,3] [] [] t77707 = true := by
  dsimp only [t77707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116763_ok,t116764_ok,t116765_ok,t116766_ok,t116767_ok]
  decide +kernel
def t77706 : CertTree := (.dual 10005 [(189,p 0x172d4916a4172ce616729134618830c2),(566,p 0x172d4916a41724e612728f34618830c2),(943,p 0xa52818c6)] [])
theorem t77706_ok : checkTreeNode 12 85 10 [2,4,0,0,1,7,0,5,9,0,3] [] [] t77706 = true := by
  decide +kernel
def t77705 : CertTree := (.dual 9998 [(294,p 0x175cb4a05a4e29261492913c618830c2),(294,p 0x175cb4a0524e252612928f34618830c2),(588,p 0x2eb92940d1c318818c2),(883,p 0x5c94a418c6),(882,p 0x5294)] [])
theorem t77705_ok : checkTreeNode 12 85 10 [2,4,0,0,1,7,9,5,0,0,3] [] [] t77705 = true := by
  decide +kernel
def t77704 : CertTree := (.dual 9998 [(294,p 0x175cb4a0b94730a39441c83c618830c2),(294,p 0x175cb4a0a92730939439c834618830c2),(294,p 0xbae4a5044739839ca1c318818c2),(294,p 0xbae4a503c739839ca1c318818c2),(883,p 0x5c94a418c6),(882,p 0x5294)] [])
theorem t77704_ok : checkTreeNode 12 85 10 [2,4,0,9,1,7,0,5,0,0,3] [] [] t77704 = true := by
  decide +kernel
def t77703 : CertTree := (.dual 10000 [(769,p 0x175cb4a0b92730939478c41862083102),(193,p 0xba64a5044739839ca),(1153,p 0x2a4a52)] [])
theorem t77703_ok : checkTreeNode 12 85 10 [2,4,9,0,1,7,0,5,0,0,3] [] [] t77703 = true := by
  decide +kernel
def t77702 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t77702_ok : checkTreeNode 12 85 10 [2,4,0,0,1,7,0,5,0,0,3] [9] [] t77702 = true := by
  decide +kernel
def t77701 : CertTree := (.dual 10000 [(476,p 0x992628f2c518828c2),(476,p 0x890628d2c518828c2),(477,p 0x78e628b1c318818c2)] [])
theorem t77701_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,5,9,8,7,3] [] [] t77701 = true := by
  decide +kernel
def t77700 : CertTree := (.conflictDup 4 6 9 11)
theorem t77700_ok : checkTreeNode 12 85 10 [2,4,0,0,1,9,5,0,8,7,3] [] [] t77700 = true := by
  decide +kernel
def t77699 : CertTree := (.conflictDup 3 5 9 11)
theorem t77699_ok : checkTreeNode 12 85 10 [2,4,0,9,1,0,5,0,8,7,3] [] [] t77699 = true := by
  decide +kernel
def t77698 : CertTree := (.conflictDup 0 3 8 10)
theorem t77698_ok : checkTreeNode 12 85 10 [2,4,9,0,1,0,5,0,8,7,3] [] [] t77698 = true := by
  decide +kernel
def t77697 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t77697_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,5,0,8,7,3] [9] [] t77697 = true := by
  decide +kernel
def t77696 : CertTree := (.dual 10 [(1,p 0x992628f2c518828c2)] [])
theorem t77696_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,5,8,9,7,3] [] [] t77696 = true := by
  decide +kernel
def t77695 : CertTree := (.conflictDup 4 6 9 11)
theorem t77695_ok : checkTreeNode 12 85 10 [2,4,0,0,1,9,5,8,0,7,3] [] [] t77695 = true := by
  decide +kernel
def t77694 : CertTree := (.conflictDup 3 5 9 11)
theorem t77694_ok : checkTreeNode 12 85 10 [2,4,0,9,1,0,5,8,0,7,3] [] [] t77694 = true := by
  decide +kernel
def t77693 : CertTree := (.conflictDup 1 3 6 8)
theorem t77693_ok : checkTreeNode 12 85 10 [2,4,9,0,1,0,5,8,0,7,3] [] [] t77693 = true := by
  decide +kernel
def t77692 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t77692_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,5,8,0,7,3] [9] [] t77692 = true := by
  decide +kernel
def t77691 : CertTree := (.advance 9 11 t116762)
theorem t77691_ok : checkTreeNode 12 85 10 [2,4,8,0,1,0,5,0,9,7,3] [] [] t77691 = true := by
  dsimp only [t77691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116762_ok]
  decide +kernel
def t77690 : CertTree := (.conflictDup 0 3 6 8)
theorem t77690_ok : checkTreeNode 12 85 10 [2,4,8,0,1,0,5,9,0,7,3] [] [] t77690 = true := by
  decide +kernel
def t77689 : CertTree := (.conflictDup 4 6 9 11)
theorem t77689_ok : checkTreeNode 12 85 10 [2,4,8,0,1,9,5,0,0,7,3] [] [] t77689 = true := by
  decide +kernel
def t77688 : CertTree := (.conflictDup 3 5 9 11)
theorem t77688_ok : checkTreeNode 12 85 10 [2,4,8,9,1,0,5,0,0,7,3] [] [] t77688 = true := by
  decide +kernel
def t77687 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t77687_ok : checkTreeNode 12 85 10 [2,4,8,0,1,0,5,0,0,7,3] [9] [] t77687 = true := by
  decide +kernel
def t77686 : CertTree := (.dual 10 [(1,p 0x992628f2c518828c2)] [])
theorem t77686_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,5,9,7,8,3] [] [] t77686 = true := by
  decide +kernel
def t77685 : CertTree := (.conflictDup 4 7 8 10)
theorem t77685_ok : checkTreeNode 12 85 10 [2,4,0,0,1,9,5,0,7,8,3] [] [] t77685 = true := by
  decide +kernel
def t77684 : CertTree := (.advance 3 5 t116761)
theorem t77684_ok : checkTreeNode 12 85 10 [2,4,0,9,1,0,5,0,7,8,3] [] [] t77684 = true := by
  dsimp only [t77684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116761_ok]
  decide +kernel
def t77683 : CertTree := (.conflictDup 0 3 8 10)
theorem t77683_ok : checkTreeNode 12 85 10 [2,4,9,0,1,0,5,0,7,8,3] [] [] t77683 = true := by
  decide +kernel
def t77682 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t77682_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,5,0,7,8,3] [9] [] t77682 = true := by
  decide +kernel
def t77681 : CertTree := (.conflictDup 1 3 9 11)
theorem t77681_ok : checkTreeNode 12 85 10 [2,4,8,0,1,0,5,0,7,9,3] [] [] t77681 = true := by
  decide +kernel
def t77680 : CertTree := (.conflictDup 0 3 6 8)
theorem t77680_ok : checkTreeNode 12 85 10 [2,4,8,0,1,0,5,9,7,0,3] [] [] t77680 = true := by
  decide +kernel
def t77679 : CertTree := (.conflictDup 0 3 5 7)
theorem t77679_ok : checkTreeNode 12 85 10 [2,4,8,0,1,9,5,0,7,0,3] [] [] t77679 = true := by
  decide +kernel
def t77678 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t77678_ok : checkTreeNode 12 85 10 [2,4,8,9,1,0,5,0,7,0,3] [] [] t77678 = true := by
  decide +kernel
def t77677 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t77677_ok : checkTreeNode 12 85 10 [2,4,8,0,1,0,5,0,7,0,3] [9] [] t77677 = true := by
  decide +kernel
def t77676 : CertTree := (.dual 10 [(1,p 0x992628f2c518828c2)] [])
theorem t77676_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,5,7,9,8,3] [] [] t77676 = true := by
  decide +kernel
def t77675 : CertTree := (.dual 9994 [(169,p 0x5cb4a05a4e2d261692913c718830c2),(170,p 0x5cb4a05a4e29261492913c718830c2),(169,p 0x5cb4a05a4e29261492913c618830c2),(1017,p 0x16948b1c318818c2)] [])
theorem t77675_ok : checkTreeNode 12 85 10 [2,4,0,0,1,9,5,7,0,8,3] [] [] t77675 = true := by
  decide +kernel
def t77674 : CertTree := (.dual 10002 [(968,p 0x5cb4a05a4e448314398834518828c2),(322,p 0x2a4a5034631418c6),(323,p 0x25291a318a)] [])
theorem t77674_ok : checkTreeNode 12 85 10 [2,4,0,9,1,0,5,7,0,8,3] [] [] t77674 = true := by
  decide +kernel
def t77673 : CertTree := (.branch false t116757 [(3,t116758),(5,t116759),(8,t116760)])
theorem t77673_ok : checkTreeNode 12 85 10 [2,4,9,0,1,0,5,7,0,8,3] [] [] t77673 = true := by
  dsimp only [t77673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116757_ok,t116758_ok,t116759_ok,t116760_ok]
  decide +kernel
def t77672 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t77672_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,5,7,0,8,3] [9] [] t77672 = true := by
  decide +kernel
def t77671 : CertTree := (.branch false t116753 [(3,t116754),(5,t116755),(7,t116756)])
theorem t77671_ok : checkTreeNode 12 85 10 [2,4,7,0,1,0,5,0,8,9,3] [] [] t77671 = true := by
  dsimp only [t77671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116753_ok,t116754_ok,t116755_ok,t116756_ok]
  decide +kernel
def t77670 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c931468a41852082902)] [])
theorem t77670_ok : checkTreeNode 12 85 10 [2,4,7,0,1,0,5,9,8,0,3] [] [] t77670 = true := by
  decide +kernel
def t77669 : CertTree := (.dual 10001 [(577,p 0xb96a4972d0712830941478c41862083102),(192,p 0x2e5a924c941c2908),(962,p 0xb96a4894202908),(192,p 0xb96a4894202108)] [])
theorem t77669_ok : checkTreeNode 12 85 10 [2,4,7,0,1,9,5,0,8,0,3] [] [] t77669 = true := by
  decide +kernel
def t77668 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t77668_ok : checkTreeNode 12 85 10 [2,4,7,9,1,0,5,0,8,0,3] [] [] t77668 = true := by
  decide +kernel
def t77667 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t77667_ok : checkTreeNode 12 85 10 [2,4,7,0,1,0,5,0,8,0,3] [9] [] t77667 = true := by
  decide +kernel
def t42138 : CertTree := (.branch false t77730 [(2,t77731),(3,t77732),(5,t77733),(6,t77734)])
theorem t42138_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,0,5,8,7,3] [] [] t42138 = true := by
  dsimp only [t42138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77730_ok,t77731_ok,t77732_ok,t77733_ok,t77734_ok]
  decide +kernel
def t42137 : CertTree := (.branch false t77725 [(2,t77726),(3,t77727),(5,t77728),(8,t77729)])
theorem t42137_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,8,5,0,7,3] [] [] t42137 = true := by
  dsimp only [t42137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77725_ok,t77726_ok,t77727_ok,t77728_ok,t77729_ok]
  decide +kernel
def t42136 : CertTree := (.advance 4 6 t77724)
theorem t42136_ok : checkTreeNode 12 85 9 [2,4,0,0,1,8,0,5,0,7,3] [] [] t42136 = true := by
  dsimp only [t42136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77724_ok]
  decide +kernel
def t42135 : CertTree := (.dual 10000 [(1111,p 0xb96941544831439882c518828c2),(556,p 0x25291a318a),(555,p 0x4a52)] [])
theorem t42135_ok : checkTreeNode 12 85 9 [2,4,0,8,1,0,0,5,0,7,3] [] [] t42135 = true := by
  decide +kernel
def t42134 : CertTree := (.branch false t77719 [(3,t77720),(5,t77721),(6,t77722),(8,t77723)])
theorem t42134_ok : checkTreeNode 12 85 9 [2,4,8,0,1,0,0,5,0,7,3] [] [] t42134 = true := by
  dsimp only [t42134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77719_ok,t77720_ok,t77721_ok,t77722_ok,t77723_ok]
  decide +kernel
def t42133 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t42133_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,0,5,0,7,3] [8] [] t42133 = true := by
  decide +kernel
def t42132 : CertTree := (.branch false t77714 [(2,t77715),(3,t77716),(5,t77717),(6,t77718)])
theorem t42132_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,0,5,7,8,3] [] [] t42132 = true := by
  dsimp only [t42132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77714_ok,t77715_ok,t77716_ok,t77717_ok,t77718_ok]
  decide +kernel
def t42131 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t42131_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,8,5,7,0,3] [] [] t42131 = true := by
  decide +kernel
def t42130 : CertTree := (.advance 4 6 t77713)
theorem t42130_ok : checkTreeNode 12 85 9 [2,4,0,0,1,8,0,5,7,0,3] [] [] t42130 = true := by
  dsimp only [t42130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77713_ok]
  decide +kernel
def t42129 : CertTree := (.dual 9999 [(833,p 0x172d4916a41544831439882c518828c2),(278,p 0x172d4916a41344731431882c518828c2),(833,p 0x5ca52479a318a)] [])
theorem t42129_ok : checkTreeNode 12 85 9 [2,4,0,8,1,0,0,5,7,0,3] [] [] t42129 = true := by
  decide +kernel
def t42128 : CertTree := (.conflictDup 1 3 7 9)
theorem t42128_ok : checkTreeNode 12 85 9 [2,4,8,0,1,0,0,5,7,0,3] [] [] t42128 = true := by
  decide +kernel
def t42127 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t42127_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,0,5,7,0,3] [8] [] t42127 = true := by
  decide +kernel
def t42126 : CertTree := (.branch false t77708 [(2,t77709),(3,t77710),(5,t77711),(8,t77712)])
theorem t42126_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,7,5,0,8,3] [] [] t42126 = true := by
  dsimp only [t42126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77708_ok,t77709_ok,t77710_ok,t77711_ok,t77712_ok]
  decide +kernel
def t42125 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t42125_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,7,5,8,0,3] [] [] t42125 = true := by
  decide +kernel
def t42124 : CertTree := (.dual 9998 [(476,p 0x175cb4a05a4e2d2612929134618828c2),(794,p 0x2ea92940b1c318818c2),(793,p 0xb92948b1c318818c2),(635,p 0x5c94a42108)] [])
theorem t42124_ok : checkTreeNode 12 85 9 [2,4,0,0,1,8,7,5,0,0,3] [] [] t42124 = true := by
  decide +kernel
def t42123 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t42123_ok : checkTreeNode 12 85 9 [2,4,0,8,1,0,7,5,0,0,3] [] [] t42123 = true := by
  decide +kernel
def t42122 : CertTree := (.conflictDup 1 3 6 8)
theorem t42122_ok : checkTreeNode 12 85 9 [2,4,8,0,1,0,7,5,0,0,3] [] [] t42122 = true := by
  decide +kernel
def t42121 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t42121_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,7,5,0,0,3] [8] [] t42121 = true := by
  decide +kernel
def t42120 : CertTree := (.branch false t77702 [(2,t77703),(3,t77704),(6,t77705),(8,t77706),(9,t77707)])
theorem t42120_ok : checkTreeNode 12 85 9 [2,4,0,0,1,7,0,5,0,0,3] [] [] t42120 = true := by
  dsimp only [t42120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77702_ok,t77703_ok,t77704_ok,t77705_ok,t77706_ok,t77707_ok]
  decide +kernel
def t42119 : CertTree := (.branch false t77697 [(2,t77698),(3,t77699),(5,t77700),(7,t77701)])
theorem t42119_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,5,0,8,7,3] [] [] t42119 = true := by
  dsimp only [t42119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77697_ok,t77698_ok,t77699_ok,t77700_ok,t77701_ok]
  decide +kernel
def t42118 : CertTree := (.branch false t77692 [(2,t77693),(3,t77694),(5,t77695),(8,t77696)])
theorem t42118_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,5,8,0,7,3] [] [] t42118 = true := by
  dsimp only [t42118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77692_ok,t77693_ok,t77694_ok,t77695_ok,t77696_ok]
  decide +kernel
def t42117 : CertTree := (.dual 10008 [(455,p 0xbae5a0e2d061682933c718838c2),(909,p 0x2e890838b1c318818c2)] [])
theorem t42117_ok : checkTreeNode 12 85 9 [2,4,0,0,1,8,5,0,0,7,3] [] [] t42117 = true := by
  decide +kernel
def t42116 : CertTree := (.dual 10004 [(156,p 0xbae5a0e4c931441883c718830c2),(469,p 0xbae5a0e4c8314398834518828c2),(313,p 0xbae520e448314398834518828c2),(1093,p 0x4a52)] [])
theorem t42116_ok : checkTreeNode 12 85 9 [2,4,0,8,1,0,5,0,0,7,3] [] [] t42116 = true := by
  decide +kernel
def t42115 : CertTree := (.branch false t77687 [(3,t77688),(5,t77689),(7,t77690),(8,t77691)])
theorem t42115_ok : checkTreeNode 12 85 9 [2,4,8,0,1,0,5,0,0,7,3] [] [] t42115 = true := by
  dsimp only [t42115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77687_ok,t77688_ok,t77689_ok,t77690_ok,t77691_ok]
  decide +kernel
def t42114 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t42114_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,5,0,0,7,3] [8] [] t42114 = true := by
  decide +kernel
def t42113 : CertTree := (.branch false t77682 [(2,t77683),(3,t77684),(5,t77685),(7,t77686)])
theorem t42113_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,5,0,7,8,3] [] [] t42113 = true := by
  dsimp only [t42113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77682_ok,t77683_ok,t77684_ok,t77685_ok,t77686_ok]
  decide +kernel
def t42112 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t42112_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,5,8,7,0,3] [] [] t42112 = true := by
  decide +kernel
def t42111 : CertTree := (.dual 10006 [(455,p 0x172d492e5a0e2d061282913c718830c2),(909,p 0x5cb524990838b1c318818c2),(454,p 0xb96a48842058e18c4)] [])
theorem t42111_ok : checkTreeNode 12 85 9 [2,4,0,0,1,8,5,0,7,0,3] [] [] t42111 = true := by
  decide +kernel
def t42110 : CertTree := (.dual 10002 [(123,p 0x172d492e5a0e4c931441883c718838c2),(741,p 0x172d492e5a0e4c8314398834518828c2),(83,p 0x172d4926420e3c731439882c518828c2)] [])
theorem t42110_ok : checkTreeNode 12 85 9 [2,4,0,8,1,0,5,0,7,0,3] [] [] t42110 = true := by
  decide +kernel
def t42109 : CertTree := (.branch false t77677 [(3,t77678),(5,t77679),(7,t77680),(9,t77681)])
theorem t42109_ok : checkTreeNode 12 85 9 [2,4,8,0,1,0,5,0,7,0,3] [] [] t42109 = true := by
  dsimp only [t42109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77677_ok,t77678_ok,t77679_ok,t77680_ok,t77681_ok]
  decide +kernel
def t42108 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t42108_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,5,0,7,0,3] [8] [] t42108 = true := by
  decide +kernel
def t42107 : CertTree := (.branch false t77672 [(2,t77673),(3,t77674),(5,t77675),(8,t77676)])
theorem t42107_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,5,7,0,8,3] [] [] t42107 = true := by
  dsimp only [t42107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77672_ok,t77673_ok,t77674_ok,t77675_ok,t77676_ok]
  decide +kernel
def t42106 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t42106_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,5,7,8,0,3] [] [] t42106 = true := by
  decide +kernel
def t42105 : CertTree := (.dual 9998 [(476,p 0x175cb4a05a4e2d2612929134618828c2),(794,p 0x2ea92940b1c318818c2),(793,p 0xb92948b1c318818c2),(635,p 0x5c94a42108)] [])
theorem t42105_ok : checkTreeNode 12 85 9 [2,4,0,0,1,8,5,7,0,0,3] [] [] t42105 = true := by
  decide +kernel
def t42104 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t42104_ok : checkTreeNode 12 85 9 [2,4,0,8,1,0,5,7,0,0,3] [] [] t42104 = true := by
  decide +kernel
def t42103 : CertTree := (.conflictDup 1 3 6 8)
theorem t42103_ok : checkTreeNode 12 85 9 [2,4,8,0,1,0,5,7,0,0,3] [] [] t42103 = true := by
  decide +kernel
def t42102 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t42102_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,5,7,0,0,3] [8] [] t42102 = true := by
  decide +kernel
def t42101 : CertTree := (.conflictDup 1 3 9 11)
theorem t42101_ok : checkTreeNode 12 85 9 [2,4,7,0,1,0,5,0,0,8,3] [] [] t42101 = true := by
  decide +kernel
def t42100 : CertTree := (.branch false t77667 [(3,t77668),(5,t77669),(7,t77670),(9,t77671)])
theorem t42100_ok : checkTreeNode 12 85 9 [2,4,7,0,1,0,5,0,8,0,3] [] [] t42100 = true := by
  dsimp only [t42100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77667_ok,t77668_ok,t77669_ok,t77670_ok,t77671_ok]
  decide +kernel
def t42099 : CertTree := (.conflictDup 0 3 6 8)
theorem t42099_ok : checkTreeNode 12 85 9 [2,4,7,0,1,0,5,8,0,0,3] [] [] t42099 = true := by
  decide +kernel
def t42098 : CertTree := (.conflictDup 0 3 5 7)
theorem t42098_ok : checkTreeNode 12 85 9 [2,4,7,0,1,8,5,0,0,0,3] [] [] t42098 = true := by
  decide +kernel
def t42097 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t42097_ok : checkTreeNode 12 85 9 [2,4,7,8,1,0,5,0,0,0,3] [] [] t42097 = true := by
  decide +kernel
def t42096 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t42096_ok : checkTreeNode 12 85 9 [2,4,7,0,1,0,5,0,0,0,3] [8] [] t42096 = true := by
  decide +kernel
def t20941 : CertTree := (.branch false t42133 [(2,t42134),(3,t42135),(5,t42136),(6,t42137),(8,t42138)])
theorem t20941_ok : checkTreeNode 12 85 8 [2,4,0,0,1,0,0,5,0,7,3] [] [] t20941 = true := by
  dsimp only [t20941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42133_ok,t42134_ok,t42135_ok,t42136_ok,t42137_ok,t42138_ok]
  decide +kernel
def t20940 : CertTree := (.branch false t42127 [(2,t42128),(3,t42129),(5,t42130),(6,t42131),(9,t42132)])
theorem t20940_ok : checkTreeNode 12 85 8 [2,4,0,0,1,0,0,5,7,0,3] [] [] t20940 = true := by
  dsimp only [t20940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42127_ok,t42128_ok,t42129_ok,t42130_ok,t42131_ok,t42132_ok]
  decide +kernel
def t20939 : CertTree := (.branch false t42121 [(2,t42122),(3,t42123),(5,t42124),(8,t42125),(9,t42126)])
theorem t20939_ok : checkTreeNode 12 85 8 [2,4,0,0,1,0,7,5,0,0,3] [] [] t20939 = true := by
  dsimp only [t20939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42121_ok,t42122_ok,t42123_ok,t42124_ok,t42125_ok,t42126_ok]
  decide +kernel
def t20938 : CertTree := (.advance 4 6 t42120)
theorem t20938_ok : checkTreeNode 12 85 8 [2,4,0,0,1,7,0,5,0,0,3] [] [] t20938 = true := by
  dsimp only [t20938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42120_ok]
  decide +kernel
def t20937 : CertTree := (.dual 10000 [(833,p 0x2eb96941344831439882c518828c2),(278,p 0x2eb96941344731431882c518828c2),(1667,p 0x1725291e318c)] [])
theorem t20937_ok : checkTreeNode 12 85 8 [2,4,0,7,1,0,0,5,0,0,3] [] [] t20937 = true := by
  decide +kernel
def t20936 : CertTree := (.dual 9 [(1,p 0x2eb96941344831468a41852082902),(1,p 0x174c94a089a318a)] [])
theorem t20936_ok : checkTreeNode 12 85 8 [2,4,7,0,1,0,0,5,0,0,3] [] [] t20936 = true := by
  decide +kernel
def t20935 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t20935_ok : checkTreeNode 12 85 8 [2,4,0,0,1,0,0,5,0,0,3] [7] [] t20935 = true := by
  decide +kernel
def t20934 : CertTree := (.branch false t42114 [(2,t42115),(3,t42116),(5,t42117),(7,t42118),(8,t42119)])
theorem t20934_ok : checkTreeNode 12 85 8 [2,4,0,0,1,0,5,0,0,7,3] [] [] t20934 = true := by
  dsimp only [t20934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42114_ok,t42115_ok,t42116_ok,t42117_ok,t42118_ok,t42119_ok]
  decide +kernel
def t20933 : CertTree := (.branch false t42108 [(2,t42109),(3,t42110),(5,t42111),(7,t42112),(9,t42113)])
theorem t20933_ok : checkTreeNode 12 85 8 [2,4,0,0,1,0,5,0,7,0,3] [] [] t20933 = true := by
  dsimp only [t20933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42108_ok,t42109_ok,t42110_ok,t42111_ok,t42112_ok,t42113_ok]
  decide +kernel
def t20932 : CertTree := (.branch false t42102 [(2,t42103),(3,t42104),(5,t42105),(8,t42106),(9,t42107)])
theorem t20932_ok : checkTreeNode 12 85 8 [2,4,0,0,1,0,5,7,0,0,3] [] [] t20932 = true := by
  dsimp only [t20932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42102_ok,t42103_ok,t42104_ok,t42105_ok,t42106_ok,t42107_ok]
  decide +kernel
def t20931 : CertTree := (.dual 10003 [(388,p 0x2ebae5a0e2d061682933c718838c2),(33,p 0x2ebae5a0e25061282913c718838c2),(129,p 0x175d1210710830b1c318818c2),(971,p 0xbae890838b1c318818c2),(129,p 0xba6890838b1c318818c2)] [])
theorem t20931_ok : checkTreeNode 12 85 8 [2,4,0,0,1,7,5,0,0,0,3] [] [] t20931 = true := by
  decide +kernel
def t20930 : CertTree := (.dual 9 [(1,p 0x2ebae520e44831439882c518828c2),(1,p 0x5c94a4318c)] [])
theorem t20930_ok : checkTreeNode 12 85 8 [2,4,0,7,1,0,5,0,0,0,3] [] [] t20930 = true := by
  decide +kernel
def t20929 : CertTree := (.branch false t42096 [(3,t42097),(5,t42098),(7,t42099),(8,t42100),(9,t42101)])
theorem t20929_ok : checkTreeNode 12 85 8 [2,4,7,0,1,0,5,0,0,0,3] [] [] t20929 = true := by
  dsimp only [t20929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42096_ok,t42097_ok,t42098_ok,t42099_ok,t42100_ok,t42101_ok]
  decide +kernel
def t20928 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t20928_ok : checkTreeNode 12 85 8 [2,4,0,0,1,0,5,0,0,0,3] [7] [] t20928 = true := by
  decide +kernel
def t9882 : CertTree := (.branch false t20935 [(2,t20936),(3,t20937),(5,t20938),(6,t20939),(8,t20940),(9,t20941)])
theorem t9882_ok : checkTreeNode 12 85 7 [2,4,0,0,1,0,0,5,0,0,3] [] [] t9882 = true := by
  dsimp only [t9882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20935_ok,t20936_ok,t20937_ok,t20938_ok,t20939_ok,t20940_ok,t20941_ok]
  decide +kernel
def t9881 : CertTree := (.branch false t20928 [(2,t20929),(3,t20930),(5,t20931),(7,t20932),(8,t20933),(9,t20934)])
theorem t9881_ok : checkTreeNode 12 85 7 [2,4,0,0,1,0,5,0,0,0,3] [] [] t9881 = true := by
  dsimp only [t9881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20928_ok,t20929_ok,t20930_ok,t20931_ok,t20932_ok,t20933_ok,t20934_ok]
  decide +kernel
def t3977 : CertTree := (.advance 0 2 t9882)
theorem t3977_ok : checkTreeNode 12 85 6 [2,4,0,0,1,0,0,5,0,0,3] [] [] t3977 = true := by
  dsimp only [t3977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9882_ok]
  decide +kernel
def t3976 : CertTree := (.advance 0 2 t9881)
theorem t3976_ok : checkTreeNode 12 85 6 [2,4,0,0,1,0,5,0,0,0,3] [] [] t3976 = true := by
  dsimp only [t3976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9881_ok]
  decide +kernel
end Pure12L85
