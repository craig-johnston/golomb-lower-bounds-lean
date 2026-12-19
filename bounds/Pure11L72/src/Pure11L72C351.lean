import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225553 : CertTree := (.conflictDup 0 3 4 7)
theorem t225553_ok : checkTreeNode 11 72 15 [4,5,12,0,1,6,14,2,8,3] [] [] t225553 = true := by
  decide +kernel
def t225552 : CertTree := (.conflictDup 0 3 3 6)
theorem t225552_ok : checkTreeNode 11 72 15 [4,5,12,14,1,6,0,2,8,3] [] [] t225552 = true := by
  decide +kernel
def t225551 : CertTree := (.dual 7 [(1,p 0x2641cc20e51a2906)] [])
theorem t225551_ok : checkTreeNode 11 72 15 [4,5,12,0,1,6,0,2,8,3] [14] [] t225551 = true := by
  decide +kernel
def t219754 : CertTree := (.branch false t225551 [(3,t225552),(6,t225553)])
theorem t219754_ok : checkTreeNode 11 72 14 [4,5,12,0,1,6,0,2,8,3] [] [] t219754 = true := by
  dsimp only [t219754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225551_ok,t225552_ok,t225553_ok]
  decide +kernel
def t206719 : CertTree := (.conflictDup 6 8 8 10)
theorem t206719_ok : checkTreeNode 11 72 13 [6,4,5,0,1,7,12,2,11,3] [] [] t206719 = true := by
  decide +kernel
def t206718 : CertTree := (.conflictDup 3 5 7 9)
theorem t206718_ok : checkTreeNode 11 72 13 [6,4,5,12,1,7,0,2,11,3] [] [] t206718 = true := by
  decide +kernel
def t206717 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t206717_ok : checkTreeNode 11 72 13 [6,4,5,0,1,7,0,2,11,3] [12] [] t206717 = true := by
  decide +kernel
def t206716 : CertTree := (.conflictDup 6 8 8 10)
theorem t206716_ok : checkTreeNode 11 72 13 [5,4,6,0,1,7,12,2,11,3] [] [] t206716 = true := by
  decide +kernel
def t206715 : CertTree := (.conflictDup 3 5 7 9)
theorem t206715_ok : checkTreeNode 11 72 13 [5,4,6,12,1,7,0,2,11,3] [] [] t206715 = true := by
  decide +kernel
def t206714 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t206714_ok : checkTreeNode 11 72 13 [5,4,6,0,1,7,0,2,11,3] [12] [] t206714 = true := by
  decide +kernel
def t206713 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t206713_ok : checkTreeNode 11 72 13 [4,5,0,0,1,6,12,2,8,3] [] [] t206713 = true := by
  decide +kernel
def t206712 : CertTree := (.conflictDup 3 5 7 10)
theorem t206712_ok : checkTreeNode 11 72 13 [4,5,0,12,1,6,0,2,8,3] [] [] t206712 = true := by
  decide +kernel
def t206711 : CertTree := (.advance 7 10 t219754)
theorem t206711_ok : checkTreeNode 11 72 13 [4,5,12,0,1,6,0,2,8,3] [] [] t206711 = true := by
  dsimp only [t206711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219754_ok]
  decide +kernel
def t206710 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t206710_ok : checkTreeNode 11 72 13 [4,5,0,0,1,6,0,2,8,3] [12] [] t206710 = true := by
  decide +kernel
def t206709 : CertTree := (.dual 2 [(1,p 0x34631418c6),(1,p 0x18c6)] [])
theorem t206709_ok : checkTreeNode 11 72 13 [4,5,0,6,1,0,12,2,8,3] [] [] t206709 = true := by
  decide +kernel
def t206708 : CertTree := (.conflictDup 4 6 7 10)
theorem t206708_ok : checkTreeNode 11 72 13 [4,5,0,6,1,12,0,2,8,3] [] [] t206708 = true := by
  decide +kernel
def t206707 : CertTree := (.dual 3 [(1,p 0x133463143188)] [])
theorem t206707_ok : checkTreeNode 11 72 13 [4,5,12,6,1,0,0,2,8,3] [] [] t206707 = true := by
  decide +kernel
def t206706 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t206706_ok : checkTreeNode 11 72 13 [4,5,0,6,1,0,0,2,8,3] [12] [] t206706 = true := by
  decide +kernel
def t182070 : CertTree := (.branch false t206717 [(3,t206718),(6,t206719)])
theorem t182070_ok : checkTreeNode 11 72 12 [6,4,5,0,1,7,0,2,11,3] [] [] t182070 = true := by
  dsimp only [t182070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206717_ok,t206718_ok,t206719_ok]
  decide +kernel
def t182069 : CertTree := (.dual 7 [(1,p 0x54a4a0524e34520c2904)] [])
theorem t182069_ok : checkTreeNode 11 72 12 [6,4,5,0,1,7,11,2,0,3] [] [] t182069 = true := by
  decide +kernel
def t182068 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t182068_ok : checkTreeNode 11 72 12 [6,4,5,11,1,7,0,2,0,3] [] [] t182068 = true := by
  decide +kernel
def t182067 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t182067_ok : checkTreeNode 11 72 12 [6,4,5,0,1,7,0,2,0,3] [11] [] t182067 = true := by
  decide +kernel
def t182066 : CertTree := (.branch false t206714 [(3,t206715),(6,t206716)])
theorem t182066_ok : checkTreeNode 11 72 12 [5,4,6,0,1,7,0,2,11,3] [] [] t182066 = true := by
  dsimp only [t182066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206714_ok,t206715_ok,t206716_ok]
  decide +kernel
def t182065 : CertTree := (.dual 10001 [(1667,p 0x1529281a2906),(833,p 0x54a4a02908)] [])
theorem t182065_ok : checkTreeNode 11 72 12 [5,4,6,0,1,7,11,2,0,3] [] [] t182065 = true := by
  decide +kernel
def t182064 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t182064_ok : checkTreeNode 11 72 12 [5,4,6,11,1,7,0,2,0,3] [] [] t182064 = true := by
  decide +kernel
def t182063 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t182063_ok : checkTreeNode 11 72 12 [5,4,6,0,1,7,0,2,0,3] [11] [] t182063 = true := by
  decide +kernel
def t182062 : CertTree := (.branch false t206710 [(2,t206711),(3,t206712),(6,t206713)])
theorem t182062_ok : checkTreeNode 11 72 12 [4,5,0,0,1,6,0,2,8,3] [] [] t182062 = true := by
  dsimp only [t182062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206710_ok,t206711_ok,t206712_ok,t206713_ok]
  decide +kernel
def t182061 : CertTree := (.branch false t206706 [(2,t206707),(5,t206708),(6,t206709)])
theorem t182061_ok : checkTreeNode 11 72 12 [4,5,0,6,1,0,0,2,8,3] [] [] t182061 = true := by
  dsimp only [t182061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206706_ok,t206707_ok,t206708_ok,t206709_ok]
  decide +kernel
def t148900 : CertTree := (.branch false t182067 [(3,t182068),(6,t182069),(8,t182070)])
theorem t148900_ok : checkTreeNode 11 72 11 [6,4,5,0,1,7,0,2,0,3] [] [] t148900 = true := by
  dsimp only [t148900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182067_ok,t182068_ok,t182069_ok,t182070_ok]
  decide +kernel
def t148899 : CertTree := (.conflictDup 1 3 7 9)
theorem t148899_ok : checkTreeNode 11 72 11 [5,4,8,0,1,6,0,2,10,3] [] [] t148899 = true := by
  decide +kernel
def t148898 : CertTree := (.conflictDup 1 3 6 8)
theorem t148898_ok : checkTreeNode 11 72 11 [5,4,8,0,1,6,10,2,0,3] [] [] t148898 = true := by
  decide +kernel
def t148897 : CertTree := (.conflictDup 0 3 3 6)
theorem t148897_ok : checkTreeNode 11 72 11 [5,4,8,10,1,6,0,2,0,3] [] [] t148897 = true := by
  decide +kernel
def t148896 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t148896_ok : checkTreeNode 11 72 11 [5,4,8,0,1,6,0,2,0,3] [10] [] t148896 = true := by
  decide +kernel
def t148895 : CertTree := (.branch false t182063 [(3,t182064),(6,t182065),(8,t182066)])
theorem t148895_ok : checkTreeNode 11 72 11 [5,4,6,0,1,7,0,2,0,3] [] [] t148895 = true := by
  dsimp only [t148895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182063_ok,t182064_ok,t182065_ok,t182066_ok]
  decide +kernel
def t148894 : CertTree := (.advance 8 10 t182062)
theorem t148894_ok : checkTreeNode 11 72 11 [4,5,0,0,1,6,0,2,8,3] [] [] t148894 = true := by
  dsimp only [t148894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182062_ok]
  decide +kernel
def t148893 : CertTree := (.conflictDup 1 3 8 10)
theorem t148893_ok : checkTreeNode 11 72 11 [4,5,8,0,1,6,0,2,10,3] [] [] t148893 = true := by
  decide +kernel
def t148892 : CertTree := (.conflictDup 0 3 4 7)
theorem t148892_ok : checkTreeNode 11 72 11 [4,5,8,0,1,6,10,2,0,3] [] [] t148892 = true := by
  decide +kernel
def t148891 : CertTree := (.conflictDup 0 3 3 6)
theorem t148891_ok : checkTreeNode 11 72 11 [4,5,8,10,1,6,0,2,0,3] [] [] t148891 = true := by
  decide +kernel
def t148890 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t148890_ok : checkTreeNode 11 72 11 [4,5,8,0,1,6,0,2,0,3] [10] [] t148890 = true := by
  decide +kernel
def t148889 : CertTree := (.advance 8 10 t182061)
theorem t148889_ok : checkTreeNode 11 72 11 [4,5,0,6,1,0,0,2,8,3] [] [] t148889 = true := by
  dsimp only [t148889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182061_ok]
  decide +kernel
def t148888 : CertTree := (.conflictDup 0 3 7 10)
theorem t148888_ok : checkTreeNode 11 72 11 [4,5,6,0,1,7,0,2,10,3] [] [] t148888 = true := by
  decide +kernel
def t148887 : CertTree := (.dual 4 [(1,p 0x152928162906)] [])
theorem t148887_ok : checkTreeNode 11 72 11 [4,5,6,0,1,7,10,2,0,3] [] [] t148887 = true := by
  decide +kernel
def t148886 : CertTree := (.conflictDup 1 3 3 5)
theorem t148886_ok : checkTreeNode 11 72 11 [4,5,6,10,1,7,0,2,0,3] [] [] t148886 = true := by
  decide +kernel
def t148885 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t148885_ok : checkTreeNode 11 72 11 [4,5,6,0,1,7,0,2,0,3] [10] [] t148885 = true := by
  decide +kernel
def t109670 : CertTree := (.advance 0 2 t148900)
theorem t109670_ok : checkTreeNode 11 72 10 [6,4,5,0,1,7,0,2,0,3] [] [] t109670 = true := by
  dsimp only [t109670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148900_ok]
  decide +kernel
def t109669 : CertTree := (.branch false t148896 [(3,t148897),(6,t148898),(8,t148899)])
theorem t109669_ok : checkTreeNode 11 72 10 [5,4,8,0,1,6,0,2,0,3] [] [] t109669 = true := by
  dsimp only [t109669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148896_ok,t148897_ok,t148898_ok,t148899_ok]
  decide +kernel
def t109668 : CertTree := (.advance 1 3 t148895)
theorem t109668_ok : checkTreeNode 11 72 10 [5,4,6,0,1,7,0,2,0,3] [] [] t109668 = true := by
  dsimp only [t109668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148895_ok]
  decide +kernel
def t109667 : CertTree := (.dual 16 [(3,p 0x88e628b14830e1882),(1,p 0xc630b14830e1882)] [])
theorem t109667_ok : checkTreeNode 11 72 10 [4,0,6,0,1,0,9,2,5,3] [] [] t109667 = true := by
  decide +kernel
def t109666 : CertTree := (.conflictDup 4 6 7 10)
theorem t109666_ok : checkTreeNode 11 72 10 [4,0,6,0,1,9,0,2,5,3] [] [] t109666 = true := by
  decide +kernel
def t109665 : CertTree := (.conflictDup 3 5 7 10)
theorem t109665_ok : checkTreeNode 11 72 10 [4,0,6,9,1,0,0,2,5,3] [] [] t109665 = true := by
  decide +kernel
def t109664 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t109664_ok : checkTreeNode 11 72 10 [4,9,6,0,1,0,0,2,5,3] [] [] t109664 = true := by
  decide +kernel
def t109663 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t109663_ok : checkTreeNode 11 72 10 [4,0,6,0,1,0,0,2,5,3] [9] [] t109663 = true := by
  decide +kernel
def t109662 : CertTree := (.conflictDup 6 8 8 10)
theorem t109662_ok : checkTreeNode 11 72 10 [4,0,7,0,1,5,9,2,8,3] [] [] t109662 = true := by
  decide +kernel
def t109661 : CertTree := (.conflictDup 3 5 7 9)
theorem t109661_ok : checkTreeNode 11 72 10 [4,0,7,9,1,5,0,2,8,3] [] [] t109661 = true := by
  decide +kernel
def t109660 : CertTree := (.conflictDup 0 2 7 10)
theorem t109660_ok : checkTreeNode 11 72 10 [4,9,7,0,1,5,0,2,8,3] [] [] t109660 = true := by
  decide +kernel
def t109659 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t109659_ok : checkTreeNode 11 72 10 [4,0,7,0,1,5,0,2,8,3] [9] [] t109659 = true := by
  decide +kernel
def t109658 : CertTree := (.conflictDup 0 2 8 10)
theorem t109658_ok : checkTreeNode 11 72 10 [4,8,7,0,1,5,0,2,9,3] [] [] t109658 = true := by
  decide +kernel
def t109657 : CertTree := (.conflictDup 1 3 4 7)
theorem t109657_ok : checkTreeNode 11 72 10 [4,8,7,0,1,5,9,2,0,3] [] [] t109657 = true := by
  decide +kernel
def t109656 : CertTree := (.conflictDup 1 3 3 6)
theorem t109656_ok : checkTreeNode 11 72 10 [4,8,7,9,1,5,0,2,0,3] [] [] t109656 = true := by
  decide +kernel
def t109655 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t109655_ok : checkTreeNode 11 72 10 [4,8,7,0,1,5,0,2,0,3] [9] [] t109655 = true := by
  decide +kernel
def t109654 : CertTree := (.conflictDup 0 2 7 9)
theorem t109654_ok : checkTreeNode 11 72 10 [4,7,8,0,1,5,0,2,9,3] [] [] t109654 = true := by
  decide +kernel
def t109653 : CertTree := (.conflictDup 0 2 6 8)
theorem t109653_ok : checkTreeNode 11 72 10 [4,7,8,0,1,5,9,2,0,3] [] [] t109653 = true := by
  decide +kernel
def t109652 : CertTree := (.conflictDup 1 3 3 6)
theorem t109652_ok : checkTreeNode 11 72 10 [4,7,8,9,1,5,0,2,0,3] [] [] t109652 = true := by
  decide +kernel
def t109651 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t109651_ok : checkTreeNode 11 72 10 [4,7,8,0,1,5,0,2,0,3] [9] [] t109651 = true := by
  decide +kernel
def t109650 : CertTree := (.conflictDup 6 8 8 10)
theorem t109650_ok : checkTreeNode 11 72 10 [4,0,5,0,1,6,9,2,8,3] [] [] t109650 = true := by
  decide +kernel
def t109649 : CertTree := (.conflictDup 3 5 7 9)
theorem t109649_ok : checkTreeNode 11 72 10 [4,0,5,9,1,6,0,2,8,3] [] [] t109649 = true := by
  decide +kernel
def t109648 : CertTree := (.conflictDup 0 2 7 10)
theorem t109648_ok : checkTreeNode 11 72 10 [4,9,5,0,1,6,0,2,8,3] [] [] t109648 = true := by
  decide +kernel
def t109647 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t109647_ok : checkTreeNode 11 72 10 [4,0,5,0,1,6,0,2,8,3] [9] [] t109647 = true := by
  decide +kernel
def t109646 : CertTree := (.conflictDup 0 2 8 10)
theorem t109646_ok : checkTreeNode 11 72 10 [4,8,5,0,1,6,0,2,9,3] [] [] t109646 = true := by
  decide +kernel
def t109645 : CertTree := (.conflictDup 0 3 5 8)
theorem t109645_ok : checkTreeNode 11 72 10 [4,8,5,0,1,6,9,2,0,3] [] [] t109645 = true := by
  decide +kernel
def t109644 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t109644_ok : checkTreeNode 11 72 10 [4,8,5,9,1,6,0,2,0,3] [] [] t109644 = true := by
  decide +kernel
def t109643 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t109643_ok : checkTreeNode 11 72 10 [4,8,5,0,1,6,0,2,0,3] [9] [] t109643 = true := by
  decide +kernel
def t109642 : CertTree := (.conflictDup 1 3 7 9)
theorem t109642_ok : checkTreeNode 11 72 10 [4,6,5,0,1,7,0,2,9,3] [] [] t109642 = true := by
  decide +kernel
def t109641 : CertTree := (.conflictDup 1 3 6 8)
theorem t109641_ok : checkTreeNode 11 72 10 [4,6,5,0,1,7,9,2,0,3] [] [] t109641 = true := by
  decide +kernel
def t109640 : CertTree := (.conflictDup 0 2 3 5)
theorem t109640_ok : checkTreeNode 11 72 10 [4,6,5,9,1,7,0,2,0,3] [] [] t109640 = true := by
  decide +kernel
def t109639 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t109639_ok : checkTreeNode 11 72 10 [4,6,5,0,1,7,0,2,0,3] [9] [] t109639 = true := by
  decide +kernel
def t109638 : CertTree := (.advance 7 9 t148894)
theorem t109638_ok : checkTreeNode 11 72 10 [4,5,0,0,1,6,0,2,8,3] [] [] t109638 = true := by
  dsimp only [t109638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148894_ok]
  decide +kernel
def t109637 : CertTree := (.branch false t148890 [(3,t148891),(6,t148892),(8,t148893)])
theorem t109637_ok : checkTreeNode 11 72 10 [4,5,8,0,1,6,0,2,0,3] [] [] t109637 = true := by
  dsimp only [t109637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148890_ok,t148891_ok,t148892_ok,t148893_ok]
  decide +kernel
def t109636 : CertTree := (.advance 7 9 t148889)
theorem t109636_ok : checkTreeNode 11 72 10 [4,5,0,6,1,0,0,2,8,3] [] [] t109636 = true := by
  dsimp only [t109636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148889_ok]
  decide +kernel
def t109635 : CertTree := (.branch false t148885 [(3,t148886),(6,t148887),(8,t148888)])
theorem t109635_ok : checkTreeNode 11 72 10 [4,5,6,0,1,7,0,2,0,3] [] [] t109635 = true := by
  dsimp only [t109635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148885_ok,t148886_ok,t148887_ok,t148888_ok]
  decide +kernel
def t70112 : CertTree := (.advance 1 3 t109670)
theorem t70112_ok : checkTreeNode 11 72 9 [6,4,5,0,1,7,0,2,0,3] [] [] t70112 = true := by
  dsimp only [t70112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109670_ok]
  decide +kernel
def t70111 : CertTree := (.dual 2 [(1,p 0x839c58e18c4)] [])
theorem t70111_ok : checkTreeNode 11 72 9 [5,4,0,0,1,6,0,2,8,3] [] [] t70111 = true := by
  decide +kernel
def t70110 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t70110_ok : checkTreeNode 11 72 9 [5,4,0,0,1,6,8,2,0,3] [] [] t70110 = true := by
  decide +kernel
def t70109 : CertTree := (.conflictDup 0 2 3 5)
theorem t70109_ok : checkTreeNode 11 72 9 [5,4,0,8,1,6,0,2,0,3] [] [] t70109 = true := by
  decide +kernel
def t70108 : CertTree := (.advance 0 2 t109669)
theorem t70108_ok : checkTreeNode 11 72 9 [5,4,8,0,1,6,0,2,0,3] [] [] t70108 = true := by
  dsimp only [t70108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109669_ok]
  decide +kernel
def t70107 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t70107_ok : checkTreeNode 11 72 9 [5,4,0,0,1,6,0,2,0,3] [8] [] t70107 = true := by
  decide +kernel
def t70106 : CertTree := (.dual 10001 [(1667,p 0x44d18c51618c4),(3333,p 0x1134631418c6)] [])
theorem t70106_ok : checkTreeNode 11 72 9 [5,4,0,6,1,0,0,2,8,3] [] [] t70106 = true := by
  decide +kernel
def t70105 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t70105_ok : checkTreeNode 11 72 9 [5,4,0,6,1,0,8,2,0,3] [] [] t70105 = true := by
  decide +kernel
def t70104 : CertTree := (.conflictDup 0 2 4 6)
theorem t70104_ok : checkTreeNode 11 72 9 [5,4,0,6,1,8,0,2,0,3] [] [] t70104 = true := by
  decide +kernel
def t70103 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t70103_ok : checkTreeNode 11 72 9 [5,4,8,6,1,0,0,2,0,3] [] [] t70103 = true := by
  decide +kernel
def t70102 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t70102_ok : checkTreeNode 11 72 9 [5,4,0,6,1,0,0,2,0,3] [8] [] t70102 = true := by
  decide +kernel
def t70101 : CertTree := (.advance 0 2 t109668)
theorem t70101_ok : checkTreeNode 11 72 9 [5,4,6,0,1,7,0,2,0,3] [] [] t70101 = true := by
  dsimp only [t70101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109668_ok]
  decide +kernel
def t70100 : CertTree := (.branch false t109663 [(1,t109664),(3,t109665),(5,t109666),(6,t109667)])
theorem t70100_ok : checkTreeNode 11 72 9 [4,0,6,0,1,0,0,2,5,3] [] [] t70100 = true := by
  dsimp only [t70100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109663_ok,t109664_ok,t109665_ok,t109666_ok,t109667_ok]
  decide +kernel
def t70099 : CertTree := (.conflictDup 6 8 8 10)
theorem t70099_ok : checkTreeNode 11 72 9 [4,0,0,0,1,5,8,2,7,3] [] [] t70099 = true := by
  decide +kernel
def t70098 : CertTree := (.conflictDup 3 5 7 9)
theorem t70098_ok : checkTreeNode 11 72 9 [4,0,0,8,1,5,0,2,7,3] [] [] t70098 = true := by
  decide +kernel
def t70097 : CertTree := (.dual 9997 [(714,p 0x1528e614729118831a3082),(2857,p 0x1084)] [])
theorem t70097_ok : checkTreeNode 11 72 9 [4,0,8,0,1,5,0,2,7,3] [] [] t70097 = true := by
  decide +kernel
def t70096 : CertTree := (.conflictDup 0 2 7 10)
theorem t70096_ok : checkTreeNode 11 72 9 [4,8,0,0,1,5,0,2,7,3] [] [] t70096 = true := by
  decide +kernel
def t70095 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t70095_ok : checkTreeNode 11 72 9 [4,0,0,0,1,5,0,2,7,3] [8] [] t70095 = true := by
  decide +kernel
def t70094 : CertTree := (.branch false t109659 [(1,t109660),(3,t109661),(6,t109662)])
theorem t70094_ok : checkTreeNode 11 72 9 [4,0,7,0,1,5,0,2,8,3] [] [] t70094 = true := by
  dsimp only [t70094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109659_ok,t109660_ok,t109661_ok,t109662_ok]
  decide +kernel
def t70093 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t70093_ok : checkTreeNode 11 72 9 [4,0,7,0,1,5,8,2,0,3] [] [] t70093 = true := by
  decide +kernel
def t70092 : CertTree := (.dual 9998 [(833,p 0x2a525054839841ca20e4162882),(417,p 0xa94940f1ce60e1882),(833,p 0x2a52501ce70a1082)] [])
theorem t70092_ok : checkTreeNode 11 72 9 [4,0,7,8,1,5,0,2,0,3] [] [] t70092 = true := by
  decide +kernel
def t70091 : CertTree := (.branch false t109655 [(3,t109656),(6,t109657),(8,t109658)])
theorem t70091_ok : checkTreeNode 11 72 9 [4,8,7,0,1,5,0,2,0,3] [] [] t70091 = true := by
  dsimp only [t70091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109655_ok,t109656_ok,t109657_ok,t109658_ok]
  decide +kernel
def t70090 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t70090_ok : checkTreeNode 11 72 9 [4,0,7,0,1,5,0,2,0,3] [8] [] t70090 = true := by
  decide +kernel
def t70089 : CertTree := (.conflictDup 0 2 8 10)
theorem t70089_ok : checkTreeNode 11 72 9 [4,7,0,0,1,5,0,2,8,3] [] [] t70089 = true := by
  decide +kernel
def t70088 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t70088_ok : checkTreeNode 11 72 9 [4,7,0,0,1,5,8,2,0,3] [] [] t70088 = true := by
  decide +kernel
def t70087 : CertTree := (.dual 9998 [(385,p 0x54a4a0a94730a39441c834618830c2),(384,p 0x54a4a0a92730939441c834618830c2),(769,p 0x54a4a018c6)] [])
theorem t70087_ok : checkTreeNode 11 72 9 [4,7,0,8,1,5,0,2,0,3] [] [] t70087 = true := by
  decide +kernel
def t70086 : CertTree := (.branch false t109651 [(3,t109652),(6,t109653),(8,t109654)])
theorem t70086_ok : checkTreeNode 11 72 9 [4,7,8,0,1,5,0,2,0,3] [] [] t70086 = true := by
  dsimp only [t70086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109651_ok,t109652_ok,t109653_ok,t109654_ok]
  decide +kernel
def t70085 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t70085_ok : checkTreeNode 11 72 9 [4,7,0,0,1,5,0,2,0,3] [8] [] t70085 = true := by
  decide +kernel
def t70084 : CertTree := (.conflictDup 0 2 8 10)
theorem t70084_ok : checkTreeNode 11 72 9 [4,7,0,5,1,0,0,2,8,3] [] [] t70084 = true := by
  decide +kernel
def t70083 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t70083_ok : checkTreeNode 11 72 9 [4,7,0,5,1,0,8,2,0,3] [] [] t70083 = true := by
  decide +kernel
def t70082 : CertTree := (.dual 11 [(1,p 0x54a4a0a92730839441c834618828c2),(4,p 0x4a52)] [])
theorem t70082_ok : checkTreeNode 11 72 9 [4,7,0,5,1,8,0,2,0,3] [] [] t70082 = true := by
  decide +kernel
def t70081 : CertTree := (.dual 10001 [(833,p 0x1529282a98c62863103186),(834,p 0xa9494134463143188)] [])
theorem t70081_ok : checkTreeNode 11 72 9 [4,7,8,5,1,0,0,2,0,3] [] [] t70081 = true := by
  decide +kernel
def t70080 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t70080_ok : checkTreeNode 11 72 9 [4,7,0,5,1,0,0,2,0,3] [8] [] t70080 = true := by
  decide +kernel
def t70079 : CertTree := (.branch false t109647 [(1,t109648),(3,t109649),(6,t109650)])
theorem t70079_ok : checkTreeNode 11 72 9 [4,0,5,0,1,6,0,2,8,3] [] [] t70079 = true := by
  dsimp only [t70079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109647_ok,t109648_ok,t109649_ok,t109650_ok]
  decide +kernel
def t70078 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t70078_ok : checkTreeNode 11 72 9 [4,0,5,0,1,6,8,2,0,3] [] [] t70078 = true := by
  decide +kernel
def t70077 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t70077_ok : checkTreeNode 11 72 9 [4,0,5,8,1,6,0,2,0,3] [] [] t70077 = true := by
  decide +kernel
def t70076 : CertTree := (.branch false t109643 [(3,t109644),(6,t109645),(8,t109646)])
theorem t70076_ok : checkTreeNode 11 72 9 [4,8,5,0,1,6,0,2,0,3] [] [] t70076 = true := by
  dsimp only [t70076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109643_ok,t109644_ok,t109645_ok,t109646_ok]
  decide +kernel
def t70075 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t70075_ok : checkTreeNode 11 72 9 [4,0,5,0,1,6,0,2,0,3] [8] [] t70075 = true := by
  decide +kernel
def t70074 : CertTree := (.branch false t109639 [(3,t109640),(6,t109641),(8,t109642)])
theorem t70074_ok : checkTreeNode 11 72 9 [4,6,5,0,1,7,0,2,0,3] [] [] t70074 = true := by
  dsimp only [t70074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109639_ok,t109640_ok,t109641_ok,t109642_ok]
  decide +kernel
def t70073 : CertTree := (.advance 0 2 t109638)
theorem t70073_ok : checkTreeNode 11 72 9 [4,5,0,0,1,6,0,2,8,3] [] [] t70073 = true := by
  dsimp only [t70073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109638_ok]
  decide +kernel
def t70072 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t70072_ok : checkTreeNode 11 72 9 [4,5,0,0,1,6,8,2,0,3] [] [] t70072 = true := by
  decide +kernel
def t70071 : CertTree := (.conflictDup 0 2 3 5)
theorem t70071_ok : checkTreeNode 11 72 9 [4,5,0,8,1,6,0,2,0,3] [] [] t70071 = true := by
  decide +kernel
def t70070 : CertTree := (.advance 0 2 t109637)
theorem t70070_ok : checkTreeNode 11 72 9 [4,5,8,0,1,6,0,2,0,3] [] [] t70070 = true := by
  dsimp only [t70070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109637_ok]
  decide +kernel
def t70069 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t70069_ok : checkTreeNode 11 72 9 [4,5,0,0,1,6,0,2,0,3] [8] [] t70069 = true := by
  decide +kernel
def t70068 : CertTree := (.advance 0 2 t109636)
theorem t70068_ok : checkTreeNode 11 72 9 [4,5,0,6,1,0,0,2,8,3] [] [] t70068 = true := by
  dsimp only [t70068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109636_ok]
  decide +kernel
def t70067 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t70067_ok : checkTreeNode 11 72 9 [4,5,0,6,1,0,8,2,0,3] [] [] t70067 = true := by
  decide +kernel
def t70066 : CertTree := (.conflictDup 0 2 4 6)
theorem t70066_ok : checkTreeNode 11 72 9 [4,5,0,6,1,8,0,2,0,3] [] [] t70066 = true := by
  decide +kernel
def t70065 : CertTree := (.dual 10001 [(833,p 0x1529282a98c62863103186),(834,p 0xa9494134463143188)] [])
theorem t70065_ok : checkTreeNode 11 72 9 [4,5,8,6,1,0,0,2,0,3] [] [] t70065 = true := by
  decide +kernel
def t70064 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t70064_ok : checkTreeNode 11 72 9 [4,5,0,6,1,0,0,2,0,3] [8] [] t70064 = true := by
  decide +kernel
def t70063 : CertTree := (.advance 0 2 t109635)
theorem t70063_ok : checkTreeNode 11 72 9 [4,5,6,0,1,7,0,2,0,3] [] [] t70063 = true := by
  dsimp only [t70063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109635_ok]
  decide +kernel
def t38344 : CertTree := (.conflictDup 0 2 8 10)
theorem t38344_ok : checkTreeNode 11 72 8 [6,4,5,0,1,0,0,2,7,3] [] [] t38344 = true := by
  decide +kernel
def t38343 : CertTree := (.conflictDup 1 3 6 8)
theorem t38343_ok : checkTreeNode 11 72 8 [6,4,5,0,1,0,7,2,0,3] [] [] t38343 = true := by
  decide +kernel
def t38342 : CertTree := (.advance 4 6 t70112)
theorem t38342_ok : checkTreeNode 11 72 8 [6,4,5,0,1,7,0,2,0,3] [] [] t38342 = true := by
  dsimp only [t38342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70112_ok]
  decide +kernel
def t38341 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t38341_ok : checkTreeNode 11 72 8 [6,4,5,7,1,0,0,2,0,3] [] [] t38341 = true := by
  decide +kernel
def t38340 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t38340_ok : checkTreeNode 11 72 8 [6,4,5,0,1,0,0,2,0,3] [7] [] t38340 = true := by
  decide +kernel
def t38339 : CertTree := (.branch false t70107 [(2,t70108),(3,t70109),(6,t70110),(8,t70111)])
theorem t38339_ok : checkTreeNode 11 72 8 [5,4,0,0,1,6,0,2,0,3] [] [] t38339 = true := by
  dsimp only [t38339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70107_ok,t70108_ok,t70109_ok,t70110_ok,t70111_ok]
  decide +kernel
def t38338 : CertTree := (.branch false t70102 [(2,t70103),(5,t70104),(6,t70105),(8,t70106)])
theorem t38338_ok : checkTreeNode 11 72 8 [5,4,0,6,1,0,0,2,0,3] [] [] t38338 = true := by
  dsimp only [t38338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70102_ok,t70103_ok,t70104_ok,t70105_ok,t70106_ok]
  decide +kernel
def t38337 : CertTree := (.conflictDup 1 3 8 10)
theorem t38337_ok : checkTreeNode 11 72 8 [5,4,6,0,1,0,0,2,7,3] [] [] t38337 = true := by
  decide +kernel
def t38336 : CertTree := (.conflictDup 0 2 6 8)
theorem t38336_ok : checkTreeNode 11 72 8 [5,4,6,0,1,0,7,2,0,3] [] [] t38336 = true := by
  decide +kernel
def t38335 : CertTree := (.advance 4 6 t70101)
theorem t38335_ok : checkTreeNode 11 72 8 [5,4,6,0,1,7,0,2,0,3] [] [] t38335 = true := by
  dsimp only [t38335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70101_ok]
  decide +kernel
def t38334 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t38334_ok : checkTreeNode 11 72 8 [5,4,6,7,1,0,0,2,0,3] [] [] t38334 = true := by
  decide +kernel
def t38333 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t38333_ok : checkTreeNode 11 72 8 [5,4,6,0,1,0,0,2,0,3] [7] [] t38333 = true := by
  decide +kernel
def t38332 : CertTree := (.advance 8 10 t70100)
theorem t38332_ok : checkTreeNode 11 72 8 [4,0,6,0,1,0,0,2,5,3] [] [] t38332 = true := by
  dsimp only [t38332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70100_ok]
  decide +kernel
def t38331 : CertTree := (.branch false t70095 [(1,t70096),(2,t70097),(3,t70098),(6,t70099)])
theorem t38331_ok : checkTreeNode 11 72 8 [4,0,0,0,1,5,0,2,7,3] [] [] t38331 = true := by
  dsimp only [t38331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70095_ok,t70096_ok,t70097_ok,t70098_ok,t70099_ok]
  decide +kernel
def t38330 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t38330_ok : checkTreeNode 11 72 8 [4,0,0,0,1,5,7,2,0,3] [] [] t38330 = true := by
  decide +kernel
def t38329 : CertTree := (.dual 5000 [(278,p 0xa94941528e614728839079a3082),(69,p 0xa94941524e612728839069a3082),(556,p 0x5494a038a1082)] [])
theorem t38329_ok : checkTreeNode 11 72 8 [4,0,0,7,1,5,0,2,0,3] [] [] t38329 = true := by
  decide +kernel
def t38328 : CertTree := (.branch false t70090 [(1,t70091),(3,t70092),(6,t70093),(8,t70094)])
theorem t38328_ok : checkTreeNode 11 72 8 [4,0,7,0,1,5,0,2,0,3] [] [] t38328 = true := by
  dsimp only [t38328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70090_ok,t70091_ok,t70092_ok,t70093_ok,t70094_ok]
  decide +kernel
def t38327 : CertTree := (.branch false t70085 [(2,t70086),(3,t70087),(6,t70088),(8,t70089)])
theorem t38327_ok : checkTreeNode 11 72 8 [4,7,0,0,1,5,0,2,0,3] [] [] t38327 = true := by
  dsimp only [t38327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70085_ok,t70086_ok,t70087_ok,t70088_ok,t70089_ok]
  decide +kernel
def t38326 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e6962882),(2,p 0x1529282a41cc1ce51a5922082),(2,p 0xa94940f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t38326_ok : checkTreeNode 11 72 8 [4,0,0,0,1,5,0,2,0,3] [7] [] t38326 = true := by
  decide +kernel
def t38325 : CertTree := (.dual 9 [(1,p 0x2668c628631058e1082),(1,p 0x1134631458a1082),(2,p 0x1134631438a1082)] [])
theorem t38325_ok : checkTreeNode 11 72 8 [4,0,0,5,1,0,0,2,7,3] [] [] t38325 = true := by
  decide +kernel
def t38324 : CertTree := (.dual 9 [(1,p 0xa94940a49c89062883105962882),(1,p 0xa4a41084)] [])
theorem t38324_ok : checkTreeNode 11 72 8 [4,0,0,5,1,0,7,2,0,3] [] [] t38324 = true := by
  decide +kernel
def t38323 : CertTree := (.dual 5000 [(278,p 0xa94941528e614728839079a3082),(69,p 0xa94941524e612728839069a3082),(556,p 0x5494a038a1082)] [])
theorem t38323_ok : checkTreeNode 11 72 8 [4,0,0,5,1,7,0,2,0,3] [] [] t38323 = true := by
  decide +kernel
def t38322 : CertTree := (.dual 10001 [(541,p 0xa949415548314398818c3162882),(405,p 0xa949415447314318818c3162882),(405,p 0x54a4a099a318a18c4122082),(1217,p 0x4a52)] [])
theorem t38322_ok : checkTreeNode 11 72 8 [4,0,7,5,1,0,0,2,0,3] [] [] t38322 = true := by
  decide +kernel
def t38321 : CertTree := (.branch false t70080 [(2,t70081),(5,t70082),(6,t70083),(8,t70084)])
theorem t38321_ok : checkTreeNode 11 72 8 [4,7,0,5,1,0,0,2,0,3] [] [] t38321 = true := by
  dsimp only [t38321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70080_ok,t70081_ok,t70082_ok,t70083_ok,t70084_ok]
  decide +kernel
def t38320 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t38320_ok : checkTreeNode 11 72 8 [4,0,0,5,1,0,0,2,0,3] [7] [] t38320 = true := by
  decide +kernel
def t38319 : CertTree := (.conflictDup 6 8 8 10)
theorem t38319_ok : checkTreeNode 11 72 8 [4,0,5,0,1,0,7,2,6,3] [] [] t38319 = true := by
  decide +kernel
def t38318 : CertTree := (.conflictDup 4 6 7 9)
theorem t38318_ok : checkTreeNode 11 72 8 [4,0,5,0,1,7,0,2,6,3] [] [] t38318 = true := by
  decide +kernel
def t38317 : CertTree := (.conflictDup 3 5 7 9)
theorem t38317_ok : checkTreeNode 11 72 8 [4,0,5,7,1,0,0,2,6,3] [] [] t38317 = true := by
  decide +kernel
def t38316 : CertTree := (.conflictDup 0 2 7 10)
theorem t38316_ok : checkTreeNode 11 72 8 [4,7,5,0,1,0,0,2,6,3] [] [] t38316 = true := by
  decide +kernel
def t38315 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t38315_ok : checkTreeNode 11 72 8 [4,0,5,0,1,0,0,2,6,3] [7] [] t38315 = true := by
  decide +kernel
def t38314 : CertTree := (.branch false t70075 [(1,t70076),(3,t70077),(6,t70078),(8,t70079)])
theorem t38314_ok : checkTreeNode 11 72 8 [4,0,5,0,1,6,0,2,0,3] [] [] t38314 = true := by
  dsimp only [t38314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70075_ok,t70076_ok,t70077_ok,t70078_ok,t70079_ok]
  decide +kernel
def t38313 : CertTree := (.conflictDup 0 2 8 10)
theorem t38313_ok : checkTreeNode 11 72 8 [4,6,5,0,1,0,0,2,7,3] [] [] t38313 = true := by
  decide +kernel
def t38312 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a2c520c2904)] [])
theorem t38312_ok : checkTreeNode 11 72 8 [4,6,5,0,1,0,7,2,0,3] [] [] t38312 = true := by
  decide +kernel
def t38311 : CertTree := (.advance 4 6 t70074)
theorem t38311_ok : checkTreeNode 11 72 8 [4,6,5,0,1,7,0,2,0,3] [] [] t38311 = true := by
  dsimp only [t38311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70074_ok]
  decide +kernel
def t38310 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t38310_ok : checkTreeNode 11 72 8 [4,6,5,7,1,0,0,2,0,3] [] [] t38310 = true := by
  decide +kernel
def t38309 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t38309_ok : checkTreeNode 11 72 8 [4,6,5,0,1,0,0,2,0,3] [7] [] t38309 = true := by
  decide +kernel
def t38308 : CertTree := (.conflictDup 0 2 7 9)
theorem t38308_ok : checkTreeNode 11 72 8 [4,5,0,0,1,0,6,2,7,3] [] [] t38308 = true := by
  decide +kernel
def t38307 : CertTree := (.conflictDup 4 6 6 8)
theorem t38307_ok : checkTreeNode 11 72 8 [4,5,0,0,1,7,6,2,0,3] [] [] t38307 = true := by
  decide +kernel
def t38306 : CertTree := (.conflictDup 3 5 6 8)
theorem t38306_ok : checkTreeNode 11 72 8 [4,5,0,7,1,0,6,2,0,3] [] [] t38306 = true := by
  decide +kernel
def t38305 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a2c520c2904)] [])
theorem t38305_ok : checkTreeNode 11 72 8 [4,5,7,0,1,0,6,2,0,3] [] [] t38305 = true := by
  decide +kernel
def t38304 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t38304_ok : checkTreeNode 11 72 8 [4,5,0,0,1,0,6,2,0,3] [7] [] t38304 = true := by
  decide +kernel
def t38303 : CertTree := (.branch false t70069 [(2,t70070),(3,t70071),(6,t70072),(8,t70073)])
theorem t38303_ok : checkTreeNode 11 72 8 [4,5,0,0,1,6,0,2,0,3] [] [] t38303 = true := by
  dsimp only [t38303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70069_ok,t70070_ok,t70071_ok,t70072_ok,t70073_ok]
  decide +kernel
def t38302 : CertTree := (.branch false t70064 [(2,t70065),(5,t70066),(6,t70067),(8,t70068)])
theorem t38302_ok : checkTreeNode 11 72 8 [4,5,0,6,1,0,0,2,0,3] [] [] t38302 = true := by
  dsimp only [t38302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70064_ok,t70065_ok,t70066_ok,t70067_ok,t70068_ok]
  decide +kernel
def t38301 : CertTree := (.conflictDup 0 2 7 9)
theorem t38301_ok : checkTreeNode 11 72 8 [4,5,6,0,1,0,0,2,7,3] [] [] t38301 = true := by
  decide +kernel
def t38300 : CertTree := (.conflictDup 0 2 6 8)
theorem t38300_ok : checkTreeNode 11 72 8 [4,5,6,0,1,0,7,2,0,3] [] [] t38300 = true := by
  decide +kernel
def t38299 : CertTree := (.advance 4 6 t70063)
theorem t38299_ok : checkTreeNode 11 72 8 [4,5,6,0,1,7,0,2,0,3] [] [] t38299 = true := by
  dsimp only [t38299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70063_ok]
  decide +kernel
def t38298 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t38298_ok : checkTreeNode 11 72 8 [4,5,6,7,1,0,0,2,0,3] [] [] t38298 = true := by
  decide +kernel
def t38297 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t38297_ok : checkTreeNode 11 72 8 [4,5,6,0,1,0,0,2,0,3] [7] [] t38297 = true := by
  decide +kernel
def t18320 : CertTree := (.conflictDup 1 3 8 10)
theorem t18320_ok : checkTreeNode 11 72 7 [0,4,5,0,1,0,0,2,6,3] [] [] t18320 = true := by
  decide +kernel
def t18319 : CertTree := (.dual 10002 [(556,p 0xa94940a49c890628d1483084109),(555,p 0xa94940a49c88e628d1483084109),(556,p 0x54a4a0524e44731458a4187)] [])
theorem t18319_ok : checkTreeNode 11 72 7 [0,4,5,0,1,0,6,2,0,3] [] [] t18319 = true := by
  decide +kernel
def t18318 : CertTree := (.dual 9998 [(714,p 0xa94941528e614729118830c410d),(1429,p 0x149485)] [])
theorem t18318_ok : checkTreeNode 11 72 7 [0,4,5,0,1,6,0,2,0,3] [] [] t18318 = true := by
  decide +kernel
def t18317 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t18317_ok : checkTreeNode 11 72 7 [0,4,5,6,1,0,0,2,0,3] [] [] t18317 = true := by
  decide +kernel
def t18316 : CertTree := (.branch false t38340 [(3,t38341),(5,t38342),(6,t38343),(8,t38344)])
theorem t18316_ok : checkTreeNode 11 72 7 [6,4,5,0,1,0,0,2,0,3] [] [] t18316 = true := by
  dsimp only [t18316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38340_ok,t38341_ok,t38342_ok,t38343_ok,t38344_ok]
  decide +kernel
def t18315 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f18830a410b),(2,p 0x1529282a88e628d1483084109),(2,p 0x2a52503cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t18315_ok : checkTreeNode 11 72 7 [0,4,5,0,1,0,0,2,0,3] [6] [] t18315 = true := by
  decide +kernel
def t18314 : CertTree := (.conflictDup 0 2 8 10)
theorem t18314_ok : checkTreeNode 11 72 7 [5,4,0,0,1,0,0,2,6,3] [] [] t18314 = true := by
  decide +kernel
def t18313 : CertTree := (.dual 9999 [(1304,p 0xa94940a49c890628d2c518818c2),(435,p 0x54a4a04a4e34631458e18c4)] [])
theorem t18313_ok : checkTreeNode 11 72 7 [5,4,0,0,1,0,6,2,0,3] [] [] t18313 = true := by
  decide +kernel
def t18312 : CertTree := (.advance 4 6 t38339)
theorem t18312_ok : checkTreeNode 11 72 7 [5,4,0,0,1,6,0,2,0,3] [] [] t18312 = true := by
  dsimp only [t18312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38339_ok]
  decide +kernel
def t18311 : CertTree := (.advance 3 5 t38338)
theorem t18311_ok : checkTreeNode 11 72 7 [5,4,0,6,1,0,0,2,0,3] [] [] t18311 = true := by
  dsimp only [t18311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38338_ok]
  decide +kernel
def t18310 : CertTree := (.branch false t38333 [(3,t38334),(5,t38335),(6,t38336),(8,t38337)])
theorem t18310_ok : checkTreeNode 11 72 7 [5,4,6,0,1,0,0,2,0,3] [] [] t18310 = true := by
  dsimp only [t18310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38333_ok,t38334_ok,t38335_ok,t38336_ok,t38337_ok]
  decide +kernel
def t18309 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t18309_ok : checkTreeNode 11 72 7 [5,4,0,0,1,0,0,2,0,3] [6] [] t18309 = true := by
  decide +kernel
def t18308 : CertTree := (.conflictDup 6 8 8 10)
theorem t18308_ok : checkTreeNode 11 72 7 [4,0,0,0,1,0,6,2,5,3] [] [] t18308 = true := by
  decide +kernel
def t18307 : CertTree := (.conflictDup 4 6 7 9)
theorem t18307_ok : checkTreeNode 11 72 7 [4,0,0,0,1,6,0,2,5,3] [] [] t18307 = true := by
  decide +kernel
def t18306 : CertTree := (.conflictDup 3 5 7 9)
theorem t18306_ok : checkTreeNode 11 72 7 [4,0,0,6,1,0,0,2,5,3] [] [] t18306 = true := by
  decide +kernel
def t18305 : CertTree := (.advance 7 9 t38332)
theorem t18305_ok : checkTreeNode 11 72 7 [4,0,6,0,1,0,0,2,5,3] [] [] t18305 = true := by
  dsimp only [t18305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38332_ok]
  decide +kernel
def t18304 : CertTree := (.conflictDup 0 2 7 10)
theorem t18304_ok : checkTreeNode 11 72 7 [4,6,0,0,1,0,0,2,5,3] [] [] t18304 = true := by
  decide +kernel
def t18303 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t18303_ok : checkTreeNode 11 72 7 [4,0,0,0,1,0,0,2,5,3] [6] [] t18303 = true := by
  decide +kernel
def t18302 : CertTree := (.branch false t38326 [(1,t38327),(2,t38328),(3,t38329),(6,t38330),(8,t38331)])
theorem t18302_ok : checkTreeNode 11 72 7 [4,0,0,0,1,5,0,2,0,3] [] [] t18302 = true := by
  dsimp only [t18302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38326_ok,t38327_ok,t38328_ok,t38329_ok,t38330_ok,t38331_ok]
  decide +kernel
def t18301 : CertTree := (.branch false t38320 [(1,t38321),(2,t38322),(5,t38323),(6,t38324),(8,t38325)])
theorem t18301_ok : checkTreeNode 11 72 7 [4,0,0,5,1,0,0,2,0,3] [] [] t18301 = true := by
  dsimp only [t18301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38320_ok,t38321_ok,t38322_ok,t38323_ok,t38324_ok,t38325_ok]
  decide +kernel
def t18300 : CertTree := (.branch false t38315 [(1,t38316),(3,t38317),(5,t38318),(6,t38319)])
theorem t18300_ok : checkTreeNode 11 72 7 [4,0,5,0,1,0,0,2,6,3] [] [] t18300 = true := by
  dsimp only [t18300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38315_ok,t38316_ok,t38317_ok,t38318_ok,t38319_ok]
  decide +kernel
def t18299 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t18299_ok : checkTreeNode 11 72 7 [4,0,5,0,1,0,6,2,0,3] [] [] t18299 = true := by
  decide +kernel
def t18298 : CertTree := (.advance 4 6 t38314)
theorem t18298_ok : checkTreeNode 11 72 7 [4,0,5,0,1,6,0,2,0,3] [] [] t18298 = true := by
  dsimp only [t18298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38314_ok]
  decide +kernel
def t18297 : CertTree := (.dual 20 [(2,p 0xa949415448314398818c3162882),(1,p 0x2a525044d18c50e1882),(4,p 0x4a52)] [])
theorem t18297_ok : checkTreeNode 11 72 7 [4,0,5,6,1,0,0,2,0,3] [] [] t18297 = true := by
  decide +kernel
def t18296 : CertTree := (.branch false t38309 [(3,t38310),(5,t38311),(6,t38312),(8,t38313)])
theorem t18296_ok : checkTreeNode 11 72 7 [4,6,5,0,1,0,0,2,0,3] [] [] t18296 = true := by
  dsimp only [t18296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38309_ok,t38310_ok,t38311_ok,t38312_ok,t38313_ok]
  decide +kernel
def t18295 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t18295_ok : checkTreeNode 11 72 7 [4,0,5,0,1,0,0,2,0,3] [6] [] t18295 = true := by
  decide +kernel
def t18294 : CertTree := (.conflictDup 0 2 8 10)
theorem t18294_ok : checkTreeNode 11 72 7 [4,5,0,0,1,0,0,2,6,3] [] [] t18294 = true := by
  decide +kernel
def t18293 : CertTree := (.branch false t38304 [(2,t38305),(3,t38306),(5,t38307),(8,t38308)])
theorem t18293_ok : checkTreeNode 11 72 7 [4,5,0,0,1,0,6,2,0,3] [] [] t18293 = true := by
  dsimp only [t18293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38304_ok,t38305_ok,t38306_ok,t38307_ok,t38308_ok]
  decide +kernel
def t18292 : CertTree := (.advance 4 6 t38303)
theorem t18292_ok : checkTreeNode 11 72 7 [4,5,0,0,1,6,0,2,0,3] [] [] t18292 = true := by
  dsimp only [t18292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38303_ok]
  decide +kernel
def t18291 : CertTree := (.advance 3 5 t38302)
theorem t18291_ok : checkTreeNode 11 72 7 [4,5,0,6,1,0,0,2,0,3] [] [] t18291 = true := by
  dsimp only [t18291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38302_ok]
  decide +kernel
def t18290 : CertTree := (.branch false t38297 [(3,t38298),(5,t38299),(6,t38300),(8,t38301)])
theorem t18290_ok : checkTreeNode 11 72 7 [4,5,6,0,1,0,0,2,0,3] [] [] t18290 = true := by
  dsimp only [t18290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38297_ok,t38298_ok,t38299_ok,t38300_ok,t38301_ok]
  decide +kernel
def t18289 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t18289_ok : checkTreeNode 11 72 7 [4,5,0,0,1,0,0,2,0,3] [6] [] t18289 = true := by
  decide +kernel
def t6636 : CertTree := (.dual 10000 [(714,p 0x54f1cc5163863105),(715,p 0x4cd18c5163863105),(2857,p 0x3cd18c5163863105),(714,p 0x1ce7163863105)] [])
theorem t6636_ok : checkTreeNode 11 72 6 [0,4,0,0,1,0,0,2,5,3] [] [] t6636 = true := by
  decide +kernel
def t6635 : CertTree := (.dual 10002 [(1333,p 0x15292814939120c51a58a3107),(334,p 0x15292814938d18c5163863105)] [])
theorem t6635_ok : checkTreeNode 11 72 6 [0,4,0,0,1,0,5,2,0,3] [] [] t6635 = true := by
  decide +kernel
def t6634 : CertTree := (.dual 9999 [(429,p 0x1529282a51cc28e52268c310d),(285,p 0x1529282a51cc28e51e68c310b),(286,p 0x2a52501ce7163863105),(571,p 0x5494a03863105),(4286,p 0x3)] [])
theorem t6634_ok : checkTreeNode 11 72 6 [0,4,0,0,1,5,0,2,0,3] [] [] t6634 = true := by
  decide +kernel
def t6633 : CertTree := (.dual 10000 [(909,p 0x1529282a890628731058a310b),(909,p 0x1529282268c62863103863105),(909,p 0x129483),(2728,p 0x3)] [])
theorem t6633_ok : checkTreeNode 11 72 6 [0,4,0,5,1,0,0,2,0,3] [] [] t6633 = true := by
  decide +kernel
def t6632 : CertTree := (.branch false t18315 [(0,t18316),(3,t18317),(5,t18318),(6,t18319),(8,t18320)])
theorem t6632_ok : checkTreeNode 11 72 6 [0,4,5,0,1,0,0,2,0,3] [] [] t6632 = true := by
  dsimp only [t6632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18315_ok,t18316_ok,t18317_ok,t18318_ok,t18319_ok,t18320_ok]
  decide +kernel
def t6631 : CertTree := (.branch false t18309 [(2,t18310),(3,t18311),(5,t18312),(6,t18313),(8,t18314)])
theorem t6631_ok : checkTreeNode 11 72 6 [5,4,0,0,1,0,0,2,0,3] [] [] t6631 = true := by
  dsimp only [t6631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18309_ok,t18310_ok,t18311_ok,t18312_ok,t18313_ok,t18314_ok]
  decide +kernel
def t6630 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e68a310b),(2,p 0x2a52505511cc51a5883109),(2,p 0x2a52503cf18c5163863107),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t6630_ok : checkTreeNode 11 72 6 [0,4,0,0,1,0,0,2,0,3] [5] [] t6630 = true := by
  decide +kernel
def t6629 : CertTree := (.branch false t18303 [(1,t18304),(2,t18305),(3,t18306),(5,t18307),(6,t18308)])
theorem t6629_ok : checkTreeNode 11 72 6 [4,0,0,0,1,0,0,2,5,3] [] [] t6629 = true := by
  dsimp only [t6629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18303_ok,t18304_ok,t18305_ok,t18306_ok,t18307_ok,t18308_ok]
  decide +kernel
def t6628 : CertTree := (.dual 10002 [(1176,p 0x15292814939120c51a5961882),(295,p 0x15292814939120c51658e1882),(294,p 0x1529281638a1082)] [])
theorem t6628_ok : checkTreeNode 11 72 6 [4,0,0,0,1,0,5,2,0,3] [] [] t6628 = true := by
  decide +kernel
def t6627 : CertTree := (.advance 4 6 t18302)
theorem t6627_ok : checkTreeNode 11 72 6 [4,0,0,0,1,5,0,2,0,3] [] [] t6627 = true := by
  dsimp only [t6627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18302_ok]
  decide +kernel
def t6626 : CertTree := (.advance 3 5 t18301)
theorem t6626_ok : checkTreeNode 11 72 6 [4,0,0,5,1,0,0,2,0,3] [] [] t6626 = true := by
  dsimp only [t6626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18301_ok]
  decide +kernel
def t6625 : CertTree := (.branch false t18295 [(1,t18296),(3,t18297),(5,t18298),(6,t18299),(8,t18300)])
theorem t6625_ok : checkTreeNode 11 72 6 [4,0,5,0,1,0,0,2,0,3] [] [] t6625 = true := by
  dsimp only [t6625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18295_ok,t18296_ok,t18297_ok,t18298_ok,t18299_ok,t18300_ok]
  decide +kernel
def t6624 : CertTree := (.branch false t18289 [(2,t18290),(3,t18291),(5,t18292),(6,t18293),(8,t18294)])
theorem t6624_ok : checkTreeNode 11 72 6 [4,5,0,0,1,0,0,2,0,3] [] [] t6624 = true := by
  dsimp only [t6624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18289_ok,t18290_ok,t18291_ok,t18292_ok,t18293_ok,t18294_ok]
  decide +kernel
def t6623 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e6962882),(2,p 0x2a52505511cc51a5922082),(2,p 0x2a52503cf18c51638e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t6623_ok : checkTreeNode 11 72 6 [4,0,0,0,1,0,0,2,0,3] [5] [] t6623 = true := by
  decide +kernel
def t1879 : CertTree := (.branch false t6630 [(0,t6631),(2,t6632),(3,t6633),(5,t6634),(6,t6635),(8,t6636)])
theorem t1879_ok : checkTreeNode 11 72 5 [0,4,0,0,1,0,0,2,0,3] [] [] t1879 = true := by
  dsimp only [t1879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6630_ok,t6631_ok,t6632_ok,t6633_ok,t6634_ok,t6635_ok,t6636_ok]
  decide +kernel
def t1878 : CertTree := (.branch false t6623 [(1,t6624),(2,t6625),(3,t6626),(5,t6627),(6,t6628),(8,t6629)])
theorem t1878_ok : checkTreeNode 11 72 5 [4,0,0,0,1,0,0,2,0,3] [] [] t1878 = true := by
  dsimp only [t1878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6623_ok,t6624_ok,t6625_ok,t6626_ok,t6627_ok,t6628_ok,t6629_ok]
  decide +kernel
end Pure11L72
