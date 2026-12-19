import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209654 : CertTree := (.conflictDup 4 7 8 11)
theorem t209654_ok : checkTreeNode 12 85 16 [1,7,5,0,4,6,15,3,14,9,2] [] [] t209654 = true := by
  decide +kernel
def t209653 : CertTree := (.conflictDup 3 6 8 11)
theorem t209653_ok : checkTreeNode 12 85 16 [1,7,5,15,4,6,0,3,14,9,2] [] [] t209653 = true := by
  decide +kernel
def t209652 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t209652_ok : checkTreeNode 12 85 16 [1,7,5,0,4,6,0,3,14,9,2] [15] [] t209652 = true := by
  decide +kernel
def t209651 : CertTree := (.conflictDup 4 7 8 10)
theorem t209651_ok : checkTreeNode 12 85 16 [1,7,5,0,4,6,14,3,15,9,2] [] [] t209651 = true := by
  decide +kernel
def t209650 : CertTree := (.conflictDup 2 4 5 7)
theorem t209650_ok : checkTreeNode 12 85 16 [1,7,5,15,4,6,14,3,0,9,2] [] [] t209650 = true := by
  decide +kernel
def t209649 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209649_ok : checkTreeNode 12 85 16 [1,7,5,0,4,6,14,3,0,9,2] [15] [] t209649 = true := by
  decide +kernel
def t209648 : CertTree := (.conflictDup 5 7 8 11)
theorem t209648_ok : checkTreeNode 12 85 16 [1,6,5,0,4,9,15,3,14,8,2] [] [] t209648 = true := by
  decide +kernel
def t209647 : CertTree := (.conflictDup 2 5 8 11)
theorem t209647_ok : checkTreeNode 12 85 16 [1,6,5,15,4,9,0,3,14,8,2] [] [] t209647 = true := by
  decide +kernel
def t209646 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t209646_ok : checkTreeNode 12 85 16 [1,6,5,0,4,9,0,3,14,8,2] [15] [] t209646 = true := by
  decide +kernel
def t209645 : CertTree := (.conflictDup 5 7 8 10)
theorem t209645_ok : checkTreeNode 12 85 16 [1,6,5,0,4,9,14,3,15,8,2] [] [] t209645 = true := by
  decide +kernel
def t209644 : CertTree := (.conflictDup 1 4 5 8)
theorem t209644_ok : checkTreeNode 12 85 16 [1,6,5,15,4,9,14,3,0,8,2] [] [] t209644 = true := by
  decide +kernel
def t209643 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209643_ok : checkTreeNode 12 85 16 [1,6,5,0,4,9,14,3,0,8,2] [15] [] t209643 = true := by
  decide +kernel
def t206053 : CertTree := (.branch false t209652 [(3,t209653),(6,t209654)])
theorem t206053_ok : checkTreeNode 12 85 15 [1,7,5,0,4,6,0,3,14,9,2] [] [] t206053 = true := by
  dsimp only [t206053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209652_ok,t209653_ok,t209654_ok]
  decide +kernel
def t206052 : CertTree := (.branch false t209649 [(3,t209650),(8,t209651)])
theorem t206052_ok : checkTreeNode 12 85 15 [1,7,5,0,4,6,14,3,0,9,2] [] [] t206052 = true := by
  dsimp only [t206052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209649_ok,t209650_ok,t209651_ok]
  decide +kernel
def t206051 : CertTree := (.dual 8 [(1,p 0x2e5a504c939841ca)] [])
theorem t206051_ok : checkTreeNode 12 85 15 [1,7,5,14,4,6,0,3,0,9,2] [] [] t206051 = true := by
  decide +kernel
def t206050 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t206050_ok : checkTreeNode 12 85 15 [1,7,5,0,4,6,0,3,0,9,2] [14] [] t206050 = true := by
  decide +kernel
def t206049 : CertTree := (.branch false t209646 [(3,t209647),(6,t209648)])
theorem t206049_ok : checkTreeNode 12 85 15 [1,6,5,0,4,9,0,3,14,8,2] [] [] t206049 = true := by
  dsimp only [t206049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209646_ok,t209647_ok,t209648_ok]
  decide +kernel
def t206048 : CertTree := (.branch false t209643 [(3,t209644),(8,t209645)])
theorem t206048_ok : checkTreeNode 12 85 15 [1,6,5,0,4,9,14,3,0,8,2] [] [] t206048 = true := by
  dsimp only [t206048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209643_ok,t209644_ok,t209645_ok]
  decide +kernel
def t206047 : CertTree := (.dual 10002 [(714,p 0x5cb4a0992730839439c8),(715,p 0x2e5a5044839839ca)] [])
theorem t206047_ok : checkTreeNode 12 85 15 [1,6,5,14,4,9,0,3,0,8,2] [] [] t206047 = true := by
  decide +kernel
def t206046 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t206046_ok : checkTreeNode 12 85 15 [1,6,5,0,4,9,0,3,0,8,2] [14] [] t206046 = true := by
  decide +kernel
def t196373 : CertTree := (.branch false t206050 [(3,t206051),(6,t206052),(8,t206053)])
theorem t196373_ok : checkTreeNode 12 85 14 [1,7,5,0,4,6,0,3,0,9,2] [] [] t196373 = true := by
  dsimp only [t196373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206050_ok,t206051_ok,t206052_ok,t206053_ok]
  decide +kernel
def t196372 : CertTree := (.branch false t206046 [(3,t206047),(6,t206048),(8,t206049)])
theorem t196372_ok : checkTreeNode 12 85 14 [1,6,5,0,4,9,0,3,0,8,2] [] [] t196372 = true := by
  dsimp only [t196372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206046_ok,t206047_ok,t206048_ok,t206049_ok]
  decide +kernel
def t176181 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t176181_ok : checkTreeNode 12 85 13 [1,6,0,5,4,0,12,3,11,8,2] [] [] t176181 = true := by
  decide +kernel
def t176180 : CertTree := (.conflictDup 3 6 8 11)
theorem t176180_ok : checkTreeNode 12 85 13 [1,6,0,5,4,12,0,3,11,8,2] [] [] t176180 = true := by
  decide +kernel
def t176179 : CertTree := (.conflictDup 2 5 8 11)
theorem t176179_ok : checkTreeNode 12 85 13 [1,6,12,5,4,0,0,3,11,8,2] [] [] t176179 = true := by
  decide +kernel
def t176178 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t176178_ok : checkTreeNode 12 85 13 [1,6,0,5,4,0,0,3,11,8,2] [12] [] t176178 = true := by
  decide +kernel
def t176177 : CertTree := (.conflictDup 3 6 8 10)
theorem t176177_ok : checkTreeNode 12 85 13 [1,6,0,5,4,11,0,3,12,8,2] [] [] t176177 = true := by
  decide +kernel
def t176176 : CertTree := (.conflictDup 4 6 6 8)
theorem t176176_ok : checkTreeNode 12 85 13 [1,6,0,5,4,11,12,3,0,8,2] [] [] t176176 = true := by
  decide +kernel
def t176175 : CertTree := (.dual 20 [(1,p 0x5cb4a0992730839441c8),(2,p 0x2e5a5044839839ca)] [])
theorem t176175_ok : checkTreeNode 12 85 13 [1,6,12,5,4,11,0,3,0,8,2] [] [] t176175 = true := by
  decide +kernel
def t176174 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t176174_ok : checkTreeNode 12 85 13 [1,6,0,5,4,11,0,3,0,8,2] [12] [] t176174 = true := by
  decide +kernel
def t176173 : CertTree := (.conflictDup 0 3 7 9)
theorem t176173_ok : checkTreeNode 12 85 13 [1,9,5,0,4,7,0,3,12,6,2] [] [] t176173 = true := by
  decide +kernel
def t176172 : CertTree := (.conflictDup 0 3 6 8)
theorem t176172_ok : checkTreeNode 12 85 13 [1,9,5,0,4,7,12,3,0,6,2] [] [] t176172 = true := by
  decide +kernel
def t176171 : CertTree := (.dual 20 [(1,p 0x5cb4a0992730839441c8),(2,p 0x2e5a5044839839ca)] [])
theorem t176171_ok : checkTreeNode 12 85 13 [1,9,5,12,4,7,0,3,0,6,2] [] [] t176171 = true := by
  decide +kernel
def t176170 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t176170_ok : checkTreeNode 12 85 13 [1,9,5,0,4,7,0,3,0,6,2] [12] [] t176170 = true := by
  decide +kernel
def t176169 : CertTree := (.advance 0 3 t196373)
theorem t176169_ok : checkTreeNode 12 85 13 [1,7,5,0,4,6,0,3,0,9,2] [] [] t176169 = true := by
  dsimp only [t176169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196373_ok]
  decide +kernel
def t176168 : CertTree := (.advance 4 6 t196372)
theorem t176168_ok : checkTreeNode 12 85 13 [1,6,5,0,4,9,0,3,0,8,2] [] [] t176168 = true := by
  dsimp only [t176168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196372_ok]
  decide +kernel
def t142706 : CertTree := (.branch false t176178 [(2,t176179),(5,t176180),(6,t176181)])
theorem t142706_ok : checkTreeNode 12 85 12 [1,6,0,5,4,0,0,3,11,8,2] [] [] t142706 = true := by
  dsimp only [t142706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176178_ok,t176179_ok,t176180_ok,t176181_ok]
  decide +kernel
def t142705 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418834518828c2),(527,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t142705_ok : checkTreeNode 12 85 12 [1,6,0,5,4,0,11,3,0,8,2] [] [] t142705 = true := by
  decide +kernel
def t142704 : CertTree := (.branch false t176174 [(2,t176175),(6,t176176),(8,t176177)])
theorem t142704_ok : checkTreeNode 12 85 12 [1,6,0,5,4,11,0,3,0,8,2] [] [] t142704 = true := by
  dsimp only [t142704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176174_ok,t176175_ok,t176176_ok,t176177_ok]
  decide +kernel
def t142703 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t142703_ok : checkTreeNode 12 85 12 [1,6,11,5,4,0,0,3,0,8,2] [] [] t142703 = true := by
  decide +kernel
def t142702 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t142702_ok : checkTreeNode 12 85 12 [1,6,0,5,4,0,0,3,0,8,2] [11] [] t142702 = true := by
  decide +kernel
def t142701 : CertTree := (.branch false t176170 [(3,t176171),(6,t176172),(8,t176173)])
theorem t142701_ok : checkTreeNode 12 85 12 [1,9,5,0,4,7,0,3,0,6,2] [] [] t142701 = true := by
  dsimp only [t142701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176170_ok,t176171_ok,t176172_ok,t176173_ok]
  decide +kernel
def t142700 : CertTree := (.advance 1 3 t176169)
theorem t142700_ok : checkTreeNode 12 85 12 [1,7,5,0,4,6,0,3,0,9,2] [] [] t142700 = true := by
  dsimp only [t142700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176169_ok]
  decide +kernel
def t142699 : CertTree := (.advance 0 3 t176168)
theorem t142699_ok : checkTreeNode 12 85 12 [1,6,5,0,4,9,0,3,0,8,2] [] [] t142699 = true := by
  dsimp only [t142699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176168_ok]
  decide +kernel
def t103588 : CertTree := (.branch false t142702 [(2,t142703),(5,t142704),(6,t142705),(8,t142706)])
theorem t103588_ok : checkTreeNode 12 85 11 [1,6,0,5,4,0,0,3,0,8,2] [] [] t103588 = true := by
  dsimp only [t103588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142702_ok,t142703_ok,t142704_ok,t142705_ok,t142706_ok]
  decide +kernel
def t103587 : CertTree := (.advance 4 6 t142701)
theorem t103587_ok : checkTreeNode 12 85 11 [1,9,5,0,4,7,0,3,0,6,2] [] [] t103587 = true := by
  dsimp only [t103587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142701_ok]
  decide +kernel
def t103586 : CertTree := (.conflictDup 1 3 9 11)
theorem t103586_ok : checkTreeNode 12 85 11 [1,7,5,0,4,0,6,3,0,10,2] [] [] t103586 = true := by
  decide +kernel
def t103585 : CertTree := (.conflictDup 0 3 7 9)
theorem t103585_ok : checkTreeNode 12 85 11 [1,7,5,0,4,0,6,3,10,0,2] [] [] t103585 = true := by
  decide +kernel
def t103584 : CertTree := (.dual 10002 [(345,p 0xbae5a50292712930949488e41862083102),(1034,p 0x174c94a02908),(1724,p 0x174c94a02108),(1035,p 0x5c94a42108)] [])
theorem t103584_ok : checkTreeNode 12 85 11 [1,7,5,0,4,10,6,3,0,0,2] [] [] t103584 = true := by
  decide +kernel
def t103583 : CertTree := (.dual 9998 [(357,p 0x2eb96940b49c99062873103186),(714,p 0x175cb4a05a4e4483143988),(715,p 0xb528318c)] [])
theorem t103583_ok : checkTreeNode 12 85 11 [1,7,5,10,4,0,6,3,0,0,2] [] [] t103583 = true := by
  decide +kernel
def t103582 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t103582_ok : checkTreeNode 12 85 11 [1,7,5,0,4,0,6,3,0,0,2] [10] [] t103582 = true := by
  decide +kernel
def t103581 : CertTree := (.advance 9 11 t142700)
theorem t103581_ok : checkTreeNode 12 85 11 [1,7,5,0,4,6,0,3,0,9,2] [] [] t103581 = true := by
  dsimp only [t103581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142700_ok]
  decide +kernel
def t103580 : CertTree := (.advance 1 3 t142699)
theorem t103580_ok : checkTreeNode 12 85 11 [1,6,5,0,4,9,0,3,0,8,2] [] [] t103580 = true := by
  dsimp only [t103580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142699_ok]
  decide +kernel
def t65663 : CertTree := (.advance 9 11 t103588)
theorem t65663_ok : checkTreeNode 12 85 10 [1,6,0,5,4,0,0,3,0,8,2] [] [] t65663 = true := by
  dsimp only [t65663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103588_ok]
  decide +kernel
def t65662 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65662_ok : checkTreeNode 12 85 10 [1,0,5,0,4,0,7,3,9,6,2] [] [] t65662 = true := by
  decide +kernel
def t65661 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938d10830e1882),(1731,p 0xa1082)] [])
theorem t65661_ok : checkTreeNode 12 85 10 [1,0,5,0,4,9,7,3,0,6,2] [] [] t65661 = true := by
  decide +kernel
def t65660 : CertTree := (.dual 10000 [(370,p 0x5cb4a05a4e44831441881cc3162882),(741,p 0x2e5a502d2722418a1cc4162882),(556,p 0xa1082)] [])
theorem t65660_ok : checkTreeNode 12 85 10 [1,0,5,9,4,0,7,3,0,6,2] [] [] t65660 = true := by
  decide +kernel
def t65659 : CertTree := (.conflictDup 0 2 6 8)
theorem t65659_ok : checkTreeNode 12 85 10 [1,9,5,0,4,0,7,3,0,6,2] [] [] t65659 = true := by
  decide +kernel
def t65658 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65658_ok : checkTreeNode 12 85 10 [1,0,5,0,4,0,7,3,0,6,2] [9] [] t65658 = true := by
  decide +kernel
def t65657 : CertTree := (.dual 10 [(2,p 0x1120e60e728d14830e1882),(1,p 0xa1082)] [])
theorem t65657_ok : checkTreeNode 12 85 10 [1,0,5,0,4,7,0,3,9,6,2] [] [] t65657 = true := by
  decide +kernel
def t65656 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938d10830e1882),(1731,p 0xa1082)] [])
theorem t65656_ok : checkTreeNode 12 85 10 [1,0,5,0,4,7,9,3,0,6,2] [] [] t65656 = true := by
  decide +kernel
def t65655 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65655_ok : checkTreeNode 12 85 10 [1,0,5,9,4,7,0,3,0,6,2] [] [] t65655 = true := by
  decide +kernel
def t65654 : CertTree := (.advance 0 2 t103587)
theorem t65654_ok : checkTreeNode 12 85 10 [1,9,5,0,4,7,0,3,0,6,2] [] [] t65654 = true := by
  dsimp only [t65654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103587_ok]
  decide +kernel
def t65653 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65653_ok : checkTreeNode 12 85 10 [1,0,5,0,4,7,0,3,0,6,2] [9] [] t65653 = true := by
  decide +kernel
def t65652 : CertTree := (.branch false t103582 [(3,t103583),(5,t103584),(8,t103585),(9,t103586)])
theorem t65652_ok : checkTreeNode 12 85 10 [1,7,5,0,4,0,6,3,0,0,2] [] [] t65652 = true := by
  dsimp only [t65652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103582_ok,t103583_ok,t103584_ok,t103585_ok,t103586_ok]
  decide +kernel
def t65651 : CertTree := (.advance 4 6 t103581)
theorem t65651_ok : checkTreeNode 12 85 10 [1,7,5,0,4,6,0,3,0,9,2] [] [] t65651 = true := by
  dsimp only [t65651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103581_ok]
  decide +kernel
def t65650 : CertTree := (.conflictDup 1 3 7 9)
theorem t65650_ok : checkTreeNode 12 85 10 [1,7,5,0,4,6,0,3,9,0,2] [] [] t65650 = true := by
  decide +kernel
def t65649 : CertTree := (.conflictDup 1 3 6 8)
theorem t65649_ok : checkTreeNode 12 85 10 [1,7,5,0,4,6,9,3,0,0,2] [] [] t65649 = true := by
  decide +kernel
def t65648 : CertTree := (.conflictDup 0 3 3 5)
theorem t65648_ok : checkTreeNode 12 85 10 [1,7,5,9,4,6,0,3,0,0,2] [] [] t65648 = true := by
  decide +kernel
def t65647 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t65647_ok : checkTreeNode 12 85 10 [1,7,5,0,4,6,0,3,0,0,2] [9] [] t65647 = true := by
  decide +kernel
def t65646 : CertTree := (.conflictDup 0 3 7 9)
theorem t65646_ok : checkTreeNode 12 85 10 [1,6,5,0,4,0,0,3,9,8,2] [] [] t65646 = true := by
  decide +kernel
def t65645 : CertTree := (.conflictDup 0 3 6 8)
theorem t65645_ok : checkTreeNode 12 85 10 [1,6,5,0,4,0,9,3,0,8,2] [] [] t65645 = true := by
  decide +kernel
def t65644 : CertTree := (.advance 9 11 t103580)
theorem t65644_ok : checkTreeNode 12 85 10 [1,6,5,0,4,9,0,3,0,8,2] [] [] t65644 = true := by
  dsimp only [t65644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103580_ok]
  decide +kernel
def t65643 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t65643_ok : checkTreeNode 12 85 10 [1,6,5,9,4,0,0,3,0,8,2] [] [] t65643 = true := by
  decide +kernel
def t65642 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t65642_ok : checkTreeNode 12 85 10 [1,6,5,0,4,0,0,3,0,8,2] [9] [] t65642 = true := by
  decide +kernel
def t35249 : CertTree := (.advance 3 5 t65663)
theorem t35249_ok : checkTreeNode 12 85 9 [1,6,0,5,4,0,0,3,0,8,2] [] [] t35249 = true := by
  dsimp only [t35249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65663_ok]
  decide +kernel
def t35248 : CertTree := (.dual 10003 [(625,p 0x172d4916a4174c8314418834518828c2),(417,p 0x172d4916a41344731431882c518828c2),(625,p 0xb528318c),(625,p 0x5a94)] [])
theorem t35248_ok : checkTreeNode 12 85 9 [1,6,0,5,4,0,0,3,8,0,2] [] [] t35248 = true := by
  decide +kernel
def t35247 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t35247_ok : checkTreeNode 12 85 9 [1,6,0,5,4,0,8,3,0,0,2] [] [] t35247 = true := by
  decide +kernel
def t35246 : CertTree := (.dual 9998 [(714,p 0x175cb4a0a92730939441c834618830c2),(119,p 0x175cb4a0992730839441c834618830c2),(238,p 0x5c94a439ce),(1667,p 0x2e4a52),(238,p 0x5a94)] [])
theorem t35246_ok : checkTreeNode 12 85 9 [1,6,0,5,4,8,0,3,0,0,2] [] [] t35246 = true := by
  decide +kernel
def t35245 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t35245_ok : checkTreeNode 12 85 9 [1,6,8,5,4,0,0,3,0,0,2] [] [] t35245 = true := by
  decide +kernel
def t35244 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t35244_ok : checkTreeNode 12 85 9 [1,6,0,5,4,0,0,3,0,0,2] [8] [] t35244 = true := by
  decide +kernel
def t35243 : CertTree := (.branch false t65658 [(1,t65659),(3,t65660),(5,t65661),(8,t65662)])
theorem t35243_ok : checkTreeNode 12 85 9 [1,0,5,0,4,0,7,3,0,6,2] [] [] t35243 = true := by
  dsimp only [t35243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65658_ok,t65659_ok,t65660_ok,t65661_ok,t65662_ok]
  decide +kernel
def t35242 : CertTree := (.branch false t65653 [(1,t65654),(3,t65655),(6,t65656),(8,t65657)])
theorem t35242_ok : checkTreeNode 12 85 9 [1,0,5,0,4,7,0,3,0,6,2] [] [] t35242 = true := by
  dsimp only [t35242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65653_ok,t65654_ok,t65655_ok,t65656_ok,t65657_ok]
  decide +kernel
def t35241 : CertTree := (.advance 6 8 t65652)
theorem t35241_ok : checkTreeNode 12 85 9 [1,7,5,0,4,0,6,3,0,0,2] [] [] t35241 = true := by
  dsimp only [t35241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65652_ok]
  decide +kernel
def t35240 : CertTree := (.dual 10001 [(213,p 0x1728e610728d1883122082),(319,p 0x1320e60e728d1883122082),(319,p 0x1120e60e728d14830e1882),(1383,p 0x88e730b10830e1882)] [])
theorem t35240_ok : checkTreeNode 12 85 9 [1,0,5,0,4,6,0,3,8,7,2] [] [] t35240 = true := by
  decide +kernel
def t35239 : CertTree := (.dual 10004 [(556,p 0x5cb4a05a4e2d2616929120831a3082),(277,p 0x17292812938b14830e1882),(834,p 0xe1882)] [])
theorem t35239_ok : checkTreeNode 12 85 9 [1,0,5,0,4,6,8,3,0,7,2] [] [] t35239 = true := by
  decide +kernel
def t35238 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t35238_ok : checkTreeNode 12 85 9 [1,0,5,8,4,6,0,3,0,7,2] [] [] t35238 = true := by
  decide +kernel
def t35237 : CertTree := (.conflictDup 0 2 9 11)
theorem t35237_ok : checkTreeNode 12 85 9 [1,8,5,0,4,6,0,3,0,7,2] [] [] t35237 = true := by
  decide +kernel
def t35236 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t35236_ok : checkTreeNode 12 85 9 [1,0,5,0,4,6,0,3,0,7,2] [8] [] t35236 = true := by
  decide +kernel
def t35235 : CertTree := (.branch false t65647 [(3,t65648),(6,t65649),(8,t65650),(9,t65651)])
theorem t35235_ok : checkTreeNode 12 85 9 [1,7,5,0,4,6,0,3,0,0,2] [] [] t35235 = true := by
  dsimp only [t35235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65647_ok,t65648_ok,t65649_ok,t65650_ok,t65651_ok]
  decide +kernel
def t35234 : CertTree := (.branch false t65642 [(3,t65643),(5,t65644),(6,t65645),(8,t65646)])
theorem t35234_ok : checkTreeNode 12 85 9 [1,6,5,0,4,0,0,3,0,8,2] [] [] t35234 = true := by
  dsimp only [t35234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65642_ok,t65643_ok,t65644_ok,t65645_ok,t65646_ok]
  decide +kernel
def t35233 : CertTree := (.conflictDup 1 3 7 9)
theorem t35233_ok : checkTreeNode 12 85 9 [1,6,5,0,4,0,0,3,8,0,2] [] [] t35233 = true := by
  decide +kernel
def t35232 : CertTree := (.conflictDup 1 3 6 8)
theorem t35232_ok : checkTreeNode 12 85 9 [1,6,5,0,4,0,8,3,0,0,2] [] [] t35232 = true := by
  decide +kernel
def t35231 : CertTree := (.conflictDup 0 3 4 6)
theorem t35231_ok : checkTreeNode 12 85 9 [1,6,5,0,4,8,0,3,0,0,2] [] [] t35231 = true := by
  decide +kernel
def t35230 : CertTree := (.conflictDup 0 3 3 5)
theorem t35230_ok : checkTreeNode 12 85 9 [1,6,5,8,4,0,0,3,0,0,2] [] [] t35230 = true := by
  decide +kernel
def t35229 : CertTree := (.dual 48 [(2,p 0x2eb9694174c831478c41852082902),(1,p 0x2eb96941344731468a41842082102),(2,p 0x2eb96941144731468841842082102),(3,p 0xb9694913c63142908),(1,p 0x5a943c63182108)] [])
theorem t35229_ok : checkTreeNode 12 85 9 [1,6,5,0,4,0,0,3,0,0,2] [8] [] t35229 = true := by
  decide +kernel
def t17836 : CertTree := (.dual 2 [(1,p 0x1134631438a1082)] [])
theorem t17836_ok : checkTreeNode 12 85 8 [1,0,0,5,4,0,0,3,7,6,2] [] [] t17836 = true := by
  decide +kernel
def t17835 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t17835_ok : checkTreeNode 12 85 8 [1,0,0,5,4,0,7,3,0,6,2] [] [] t17835 = true := by
  decide +kernel
def t17834 : CertTree := (.dual 3333 [(22,p 0xb9694172ce612728939069a3082),(241,p 0xb96941724e610728839069a3082),(88,p 0xb92940739c48a1082),(263,p 0x25290a1082)] [])
theorem t17834_ok : checkTreeNode 12 85 8 [1,0,0,5,4,7,0,3,0,6,2] [] [] t17834 = true := by
  decide +kernel
def t17833 : CertTree := (.dual 10001 [(156,p 0xb96941744831439881cc3162882),(313,p 0xb96941744731439881cc3162882),(312,p 0xb969415447314398818c3162882),(157,p 0xb969415447314318818c3162882),(156,p 0xb969413447314318818c3162882),(156,p 0xb9694113c7314318818c3162882)] [])
theorem t17833_ok : checkTreeNode 12 85 8 [1,0,7,5,4,0,0,3,0,6,2] [] [] t17833 = true := by
  decide +kernel
def t17832 : CertTree := (.conflictDup 0 2 9 11)
theorem t17832_ok : checkTreeNode 12 85 8 [1,7,0,5,4,0,0,3,0,6,2] [] [] t17832 = true := by
  decide +kernel
def t17831 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t17831_ok : checkTreeNode 12 85 8 [1,0,0,5,4,0,0,3,0,6,2] [7] [] t17831 = true := by
  decide +kernel
def t17830 : CertTree := (.branch false t35244 [(2,t35245),(5,t35246),(6,t35247),(8,t35248),(9,t35249)])
theorem t17830_ok : checkTreeNode 12 85 8 [1,6,0,5,4,0,0,3,0,0,2] [] [] t17830 = true := by
  dsimp only [t17830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35244_ok,t35245_ok,t35246_ok,t35247_ok,t35248_ok,t35249_ok]
  decide +kernel
def t17829 : CertTree := (.dual 10000 [(111,p 0x2eb90628d1883122082),(1111,p 0x2688e628d1483122082),(667,p 0x89e318a14840e1882),(111,p 0x318c)] [])
theorem t17829_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,0,3,7,6,2] [] [] t17829 = true := by
  decide +kernel
def t17828 : CertTree := (.advance 9 11 t35243)
theorem t17828_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,7,3,0,6,2] [] [] t17828 = true := by
  dsimp only [t17828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35243_ok]
  decide +kernel
def t17827 : CertTree := (.advance 9 11 t35242)
theorem t17827_ok : checkTreeNode 12 85 8 [1,0,5,0,4,7,0,3,0,6,2] [] [] t17827 = true := by
  dsimp only [t17827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35242_ok]
  decide +kernel
def t17826 : CertTree := (.dual 10001 [(156,p 0xb96941744831439881cc3162882),(313,p 0xb96941744731439881cc3162882),(312,p 0xb969415447314398818c3162882),(157,p 0xb969415447314318818c3162882),(156,p 0xb969413447314318818c3162882),(156,p 0xb9694113c7314318818c3162882)] [])
theorem t17826_ok : checkTreeNode 12 85 8 [1,0,5,7,4,0,0,3,0,6,2] [] [] t17826 = true := by
  decide +kernel
def t17825 : CertTree := (.conflictDup 0 2 9 11)
theorem t17825_ok : checkTreeNode 12 85 8 [1,7,5,0,4,0,0,3,0,6,2] [] [] t17825 = true := by
  decide +kernel
def t17824 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t17824_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,0,3,0,6,2] [7] [] t17824 = true := by
  decide +kernel
def t17823 : CertTree := (.conflictDup 6 8 9 11)
theorem t17823_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,6,3,0,7,2] [] [] t17823 = true := by
  decide +kernel
def t17822 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t17822_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,6,3,7,0,2] [] [] t17822 = true := by
  decide +kernel
def t17821 : CertTree := (.dual 10002 [(625,p 0x175cb4a05a4e2d2614929120831a3082),(938,p 0x1725290e1882)] [])
theorem t17821_ok : checkTreeNode 12 85 8 [1,0,5,0,4,7,6,3,0,0,2] [] [] t17821 = true := by
  decide +kernel
def t17820 : CertTree := (.dual 10002 [(531,p 0x175cb4a05a4e4c8314398818c3162882),(439,p 0x175cb4a04a4e447314398818c3162882),(151,p 0x5d729281a318a18c40a1082),(19,p 0x5d725281a318a18c40a1082),(15,p 0x5d525281a318a18c40a1082),(19,p 0x1729291a318a18c40a1082),(351,p 0x2e525218c60a1082),(215,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t17820_ok : checkTreeNode 12 85 8 [1,0,5,7,4,0,6,3,0,0,2] [] [] t17820 = true := by
  decide +kernel
def t17819 : CertTree := (.advance 0 2 t35241)
theorem t17819_ok : checkTreeNode 12 85 8 [1,7,5,0,4,0,6,3,0,0,2] [] [] t17819 = true := by
  dsimp only [t17819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35241_ok]
  decide +kernel
def t17818 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t17818_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,6,3,0,0,2] [7] [] t17818 = true := by
  decide +kernel
def t17817 : CertTree := (.branch false t35236 [(1,t35237),(3,t35238),(6,t35239),(8,t35240)])
theorem t17817_ok : checkTreeNode 12 85 8 [1,0,5,0,4,6,0,3,0,7,2] [] [] t17817 = true := by
  dsimp only [t17817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35236_ok,t35237_ok,t35238_ok,t35239_ok,t35240_ok]
  decide +kernel
def t17816 : CertTree := (.conflictDup 4 6 7 9)
theorem t17816_ok : checkTreeNode 12 85 8 [1,0,5,0,4,6,0,3,7,0,2] [] [] t17816 = true := by
  decide +kernel
def t17815 : CertTree := (.conflictDup 4 6 6 8)
theorem t17815_ok : checkTreeNode 12 85 8 [1,0,5,0,4,6,7,3,0,0,2] [] [] t17815 = true := by
  decide +kernel
def t17814 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t17814_ok : checkTreeNode 12 85 8 [1,0,5,7,4,6,0,3,0,0,2] [] [] t17814 = true := by
  decide +kernel
def t17813 : CertTree := (.advance 0 2 t35235)
theorem t17813_ok : checkTreeNode 12 85 8 [1,7,5,0,4,6,0,3,0,0,2] [] [] t17813 = true := by
  dsimp only [t17813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35235_ok]
  decide +kernel
def t17812 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t17812_ok : checkTreeNode 12 85 8 [1,0,5,0,4,6,0,3,0,0,2] [7] [] t17812 = true := by
  decide +kernel
def t17811 : CertTree := (.branch false t35229 [(3,t35230),(5,t35231),(6,t35232),(8,t35233),(9,t35234)])
theorem t17811_ok : checkTreeNode 12 85 8 [1,6,5,0,4,0,0,3,0,0,2] [] [] t17811 = true := by
  dsimp only [t17811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35229_ok,t35230_ok,t35231_ok,t35232_ok,t35233_ok,t35234_ok]
  decide +kernel
def t8331 : CertTree := (.branch false t17831 [(1,t17832),(2,t17833),(5,t17834),(6,t17835),(8,t17836)])
theorem t8331_ok : checkTreeNode 12 85 7 [1,0,0,5,4,0,0,3,0,6,2] [] [] t8331 = true := by
  dsimp only [t8331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17831_ok,t17832_ok,t17833_ok,t17834_ok,t17835_ok,t17836_ok]
  decide +kernel
def t8330 : CertTree := (.conflictDup 3 5 7 9)
theorem t8330_ok : checkTreeNode 12 85 7 [1,0,0,5,4,0,0,3,6,0,2] [] [] t8330 = true := by
  decide +kernel
def t8329 : CertTree := (.conflictDup 3 5 6 8)
theorem t8329_ok : checkTreeNode 12 85 7 [1,0,0,5,4,0,6,3,0,0,2] [] [] t8329 = true := by
  decide +kernel
def t8328 : CertTree := (.dual 10000 [(833,p 0x2eb96941724e610728839069a3082),(209,p 0x5d729280a1082),(625,p 0x1725290a1082)] [])
theorem t8328_ok : checkTreeNode 12 85 7 [1,0,0,5,4,6,0,3,0,0,2] [] [] t8328 = true := by
  decide +kernel
def t8327 : CertTree := (.dual 10001 [(625,p 0x2eb9694174c8314398818c3162882),(208,p 0x175cb4a08a2398a18c4162882),(209,p 0x175cb4a08a2398a18c4122082),(208,p 0x175cb4a089e318a18c4122082),(417,p 0x16a50f18c60a1082)] [])
theorem t8327_ok : checkTreeNode 12 85 7 [1,0,6,5,4,0,0,3,0,0,2] [] [] t8327 = true := by
  decide +kernel
def t8326 : CertTree := (.advance 0 2 t17830)
theorem t8326_ok : checkTreeNode 12 85 7 [1,6,0,5,4,0,0,3,0,0,2] [] [] t8326 = true := by
  dsimp only [t8326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17830_ok]
  decide +kernel
def t8325 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873106962882),(1,p 0x5d72d282688e62863105922082),(2,p 0x5d72d282288e62863104922082),(3,p 0xb9694913c631438e1882),(1,p 0x16a50f18c60a1082)] [])
theorem t8325_ok : checkTreeNode 12 85 7 [1,0,0,5,4,0,0,3,0,0,2] [6] [] t8325 = true := by
  decide +kernel
def t8324 : CertTree := (.branch false t17824 [(1,t17825),(3,t17826),(5,t17827),(6,t17828),(8,t17829)])
theorem t8324_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,0,3,0,6,2] [] [] t8324 = true := by
  dsimp only [t8324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17824_ok,t17825_ok,t17826_ok,t17827_ok,t17828_ok,t17829_ok]
  decide +kernel
def t8323 : CertTree := (.dual 10002 [(728,p 0x2e5a922d482e992628d1883162882),(133,p 0x2e5a922d4826990628d1883162882),(464,p 0x2e5a922d482268c628b10830e1882),(298,p 0x16a50d18c50e1882)] [])
theorem t8323_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,0,3,6,0,2] [] [] t8323 = true := by
  decide +kernel
def t8322 : CertTree := (.branch false t17818 [(1,t17819),(3,t17820),(5,t17821),(8,t17822),(9,t17823)])
theorem t8322_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,6,3,0,0,2] [] [] t8322 = true := by
  dsimp only [t8322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17818_ok,t17819_ok,t17820_ok,t17821_ok,t17822_ok,t17823_ok]
  decide +kernel
def t8321 : CertTree := (.branch false t17812 [(1,t17813),(3,t17814),(6,t17815),(8,t17816),(9,t17817)])
theorem t8321_ok : checkTreeNode 12 85 7 [1,0,5,0,4,6,0,3,0,0,2] [] [] t8321 = true := by
  dsimp only [t8321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17812_ok,t17813_ok,t17814_ok,t17815_ok,t17816_ok,t17817_ok]
  decide +kernel
def t8320 : CertTree := (.dual 10001 [(625,p 0x2eb9694174c8314398818c3162882),(208,p 0x175cb4a08a2398a18c4162882),(209,p 0x175cb4a08a2398a18c4122082),(208,p 0x175cb4a089e318a18c4122082),(417,p 0x16a50f18c60a1082)] [])
theorem t8320_ok : checkTreeNode 12 85 7 [1,0,5,6,4,0,0,3,0,0,2] [] [] t8320 = true := by
  decide +kernel
def t8319 : CertTree := (.advance 0 2 t17811)
theorem t8319_ok : checkTreeNode 12 85 7 [1,6,5,0,4,0,0,3,0,0,2] [] [] t8319 = true := by
  dsimp only [t8319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17811_ok]
  decide +kernel
def t8318 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f1883162882),(1,p 0x5d72d282688e628d1483122082),(2,p 0x5d72d282288e628d1083122082),(3,p 0x5cb4a489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t8318_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,0,3,0,0,2] [6] [] t8318 = true := by
  decide +kernel
def t3144 : CertTree := (.branch false t8325 [(1,t8326),(2,t8327),(5,t8328),(6,t8329),(8,t8330),(9,t8331)])
theorem t3144_ok : checkTreeNode 12 85 6 [1,0,0,5,4,0,0,3,0,0,2] [] [] t3144 = true := by
  dsimp only [t3144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8325_ok,t8326_ok,t8327_ok,t8328_ok,t8329_ok,t8330_ok,t8331_ok]
  decide +kernel
def t3143 : CertTree := (.branch false t8318 [(1,t8319),(3,t8320),(5,t8321),(6,t8322),(8,t8323),(9,t8324)])
theorem t3143_ok : checkTreeNode 12 85 6 [1,0,5,0,4,0,0,3,0,0,2] [] [] t3143 = true := by
  dsimp only [t3143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8318_ok,t8319_ok,t8320_ok,t8321_ok,t8322_ok,t8323_ok,t8324_ok]
  decide +kernel
end Pure12L85
