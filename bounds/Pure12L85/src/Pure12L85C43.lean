import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210934 : CertTree := (.conflictDup 5 8 8 10)
theorem t210934_ok : checkTreeNode 12 85 18 [1,11,2,0,4,6,9,7,17,5,3] [] [] t210934 = true := by
  decide +kernel
def t210933 : CertTree := (.conflictDup 2 4 4 7)
theorem t210933_ok : checkTreeNode 12 85 18 [1,11,2,17,4,6,9,7,0,5,3] [] [] t210933 = true := by
  decide +kernel
def t210932 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210932_ok : checkTreeNode 12 85 18 [1,11,2,0,4,6,9,7,0,5,3] [17] [] t210932 = true := by
  decide +kernel
def t210242 : CertTree := (.branch false t210932 [(3,t210933),(8,t210934)])
theorem t210242_ok : checkTreeNode 12 85 17 [1,11,2,0,4,6,9,7,0,5,3] [] [] t210242 = true := by
  dsimp only [t210242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210932_ok,t210933_ok,t210934_ok]
  decide +kernel
def t208269 : CertTree := (.conflictDup 5 7 7 9)
theorem t208269_ok : checkTreeNode 12 85 16 [1,9,2,0,4,14,7,6,15,5,3] [] [] t208269 = true := by
  decide +kernel
def t208268 : CertTree := (.conflictDup 0 4 5 8)
theorem t208268_ok : checkTreeNode 12 85 16 [1,9,2,15,4,14,7,6,0,5,3] [] [] t208268 = true := by
  decide +kernel
def t208267 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208267_ok : checkTreeNode 12 85 16 [1,9,2,0,4,14,7,6,0,5,3] [15] [] t208267 = true := by
  decide +kernel
def t208266 : CertTree := (.conflictDup 4 6 8 10)
theorem t208266_ok : checkTreeNode 12 85 16 [1,9,2,0,4,15,6,7,14,5,3] [] [] t208266 = true := by
  decide +kernel
def t208265 : CertTree := (.conflictDup 3 5 8 10)
theorem t208265_ok : checkTreeNode 12 85 16 [1,9,2,15,4,0,6,7,14,5,3] [] [] t208265 = true := by
  decide +kernel
def t208264 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t208264_ok : checkTreeNode 12 85 16 [1,9,2,0,4,0,6,7,14,5,3] [15] [] t208264 = true := by
  decide +kernel
def t208263 : CertTree := (.conflictDup 5 7 8 10)
theorem t208263_ok : checkTreeNode 12 85 16 [1,9,2,0,4,14,6,7,15,5,3] [] [] t208263 = true := by
  decide +kernel
def t208262 : CertTree := (.conflictDup 0 4 5 8)
theorem t208262_ok : checkTreeNode 12 85 16 [1,9,2,15,4,14,6,7,0,5,3] [] [] t208262 = true := by
  decide +kernel
def t208261 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208261_ok : checkTreeNode 12 85 16 [1,9,2,0,4,14,6,7,0,5,3] [15] [] t208261 = true := by
  decide +kernel
def t208260 : CertTree := (.advance 6 8 t210242)
theorem t208260_ok : checkTreeNode 12 85 16 [1,11,2,0,4,6,9,7,0,5,3] [] [] t208260 = true := by
  dsimp only [t208260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210242_ok]
  decide +kernel
def t201907 : CertTree := (.dual 8 [(1,p 0x44831458a41852082902),(2,p 0x318c)] [])
theorem t201907_ok : checkTreeNode 12 85 15 [1,9,2,0,4,0,7,6,14,5,3] [] [] t201907 = true := by
  decide +kernel
def t201906 : CertTree := (.branch false t208267 [(3,t208268),(8,t208269)])
theorem t201906_ok : checkTreeNode 12 85 15 [1,9,2,0,4,14,7,6,0,5,3] [] [] t201906 = true := by
  dsimp only [t201906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208267_ok,t208268_ok,t208269_ok]
  decide +kernel
def t201905 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062863103186),(1,p 0x318c)] [])
theorem t201905_ok : checkTreeNode 12 85 15 [1,9,2,14,4,0,7,6,0,5,3] [] [] t201905 = true := by
  decide +kernel
def t201904 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t201904_ok : checkTreeNode 12 85 15 [1,9,2,0,4,0,7,6,0,5,3] [14] [] t201904 = true := by
  decide +kernel
def t201903 : CertTree := (.branch false t208264 [(3,t208265),(5,t208266)])
theorem t201903_ok : checkTreeNode 12 85 15 [1,9,2,0,4,0,6,7,14,5,3] [] [] t201903 = true := by
  dsimp only [t201903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208264_ok,t208265_ok,t208266_ok]
  decide +kernel
def t201902 : CertTree := (.branch false t208261 [(3,t208262),(8,t208263)])
theorem t201902_ok : checkTreeNode 12 85 15 [1,9,2,0,4,14,6,7,0,5,3] [] [] t201902 = true := by
  dsimp only [t201902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208261_ok,t208262_ok,t208263_ok]
  decide +kernel
def t201901 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062863103186),(1,p 0x318c)] [])
theorem t201901_ok : checkTreeNode 12 85 15 [1,9,2,14,4,0,6,7,0,5,3] [] [] t201901 = true := by
  decide +kernel
def t201900 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t201900_ok : checkTreeNode 12 85 15 [1,9,2,0,4,0,6,7,0,5,3] [14] [] t201900 = true := by
  decide +kernel
def t201899 : CertTree := (.advance 5 7 t208260)
theorem t201899_ok : checkTreeNode 12 85 15 [1,11,2,0,4,6,9,7,0,5,3] [] [] t201899 = true := by
  dsimp only [t201899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208260_ok]
  decide +kernel
def t187413 : CertTree := (.branch false t201904 [(3,t201905),(5,t201906),(8,t201907)])
theorem t187413_ok : checkTreeNode 12 85 14 [1,9,2,0,4,0,7,6,0,5,3] [] [] t187413 = true := by
  dsimp only [t187413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201904_ok,t201905_ok,t201906_ok,t201907_ok]
  decide +kernel
def t187412 : CertTree := (.branch false t201900 [(3,t201901),(5,t201902),(8,t201903)])
theorem t187412_ok : checkTreeNode 12 85 14 [1,9,2,0,4,0,6,7,0,5,3] [] [] t187412 = true := by
  dsimp only [t187412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201900_ok,t201901_ok,t201902_ok,t201903_ok]
  decide +kernel
def t187411 : CertTree := (.advance 0 3 t201899)
theorem t187411_ok : checkTreeNode 12 85 14 [1,11,2,0,4,6,9,7,0,5,3] [] [] t187411 = true := by
  dsimp only [t187411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201899_ok]
  decide +kernel
def t159810 : CertTree := (.advance 6 8 t187413)
theorem t159810_ok : checkTreeNode 12 85 13 [1,9,2,0,4,0,7,6,0,5,3] [] [] t159810 = true := by
  dsimp only [t159810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187413_ok]
  decide +kernel
def t159809 : CertTree := (.advance 6 8 t187412)
theorem t159809_ok : checkTreeNode 12 85 13 [1,9,2,0,4,0,6,7,0,5,3] [] [] t159809 = true := by
  dsimp only [t159809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187412_ok]
  decide +kernel
def t159808 : CertTree := (.advance 1 3 t187411)
theorem t159808_ok : checkTreeNode 12 85 13 [1,11,2,0,4,6,9,7,0,5,3] [] [] t159808 = true := by
  dsimp only [t159808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187411_ok]
  decide +kernel
def t121136 : CertTree := (.advance 0 3 t159810)
theorem t121136_ok : checkTreeNode 12 85 12 [1,9,2,0,4,0,7,6,0,5,3] [] [] t121136 = true := by
  dsimp only [t121136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159810_ok]
  decide +kernel
def t121135 : CertTree := (.advance 0 3 t159809)
theorem t121135_ok : checkTreeNode 12 85 12 [1,9,2,0,4,0,6,7,0,5,3] [] [] t121135 = true := by
  dsimp only [t121135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159809_ok]
  decide +kernel
def t121134 : CertTree := (.conflictDup 4 7 8 11)
theorem t121134_ok : checkTreeNode 12 85 12 [1,0,2,0,4,6,9,7,11,5,3] [] [] t121134 = true := by
  decide +kernel
def t121133 : CertTree := (.conflictDup 3 5 5 7)
theorem t121133_ok : checkTreeNode 12 85 12 [1,0,2,11,4,6,9,7,0,5,3] [] [] t121133 = true := by
  decide +kernel
def t121132 : CertTree := (.advance 0 2 t159808)
theorem t121132_ok : checkTreeNode 12 85 12 [1,11,2,0,4,6,9,7,0,5,3] [] [] t121132 = true := by
  dsimp only [t121132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159808_ok]
  decide +kernel
def t121131 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t121131_ok : checkTreeNode 12 85 12 [1,0,2,0,4,6,9,7,0,5,3] [11] [] t121131 = true := by
  decide +kernel
def t83887 : CertTree := (.advance 1 3 t121136)
theorem t83887_ok : checkTreeNode 12 85 11 [1,9,2,0,4,0,7,6,0,5,3] [] [] t83887 = true := by
  dsimp only [t83887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121136_ok]
  decide +kernel
def t83886 : CertTree := (.conflictDup 6 8 8 10)
theorem t83886_ok : checkTreeNode 12 85 11 [1,0,2,0,4,7,9,6,10,5,3] [] [] t83886 = true := by
  decide +kernel
def t83885 : CertTree := (.conflictDup 2 5 5 7)
theorem t83885_ok : checkTreeNode 12 85 11 [1,0,2,10,4,7,9,6,0,5,3] [] [] t83885 = true := by
  decide +kernel
def t83884 : CertTree := (.conflictDup 0 2 4 6)
theorem t83884_ok : checkTreeNode 12 85 11 [1,10,2,0,4,7,9,6,0,5,3] [] [] t83884 = true := by
  decide +kernel
def t83883 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83883_ok : checkTreeNode 12 85 11 [1,0,2,0,4,7,9,6,0,5,3] [10] [] t83883 = true := by
  decide +kernel
def t83882 : CertTree := (.advance 1 3 t121135)
theorem t83882_ok : checkTreeNode 12 85 11 [1,9,2,0,4,0,6,7,0,5,3] [] [] t83882 = true := by
  dsimp only [t83882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121135_ok]
  decide +kernel
def t83881 : CertTree := (.branch false t121131 [(1,t121132),(3,t121133),(8,t121134)])
theorem t83881_ok : checkTreeNode 12 85 11 [1,0,2,0,4,6,9,7,0,5,3] [] [] t83881 = true := by
  dsimp only [t83881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121131_ok,t121132_ok,t121133_ok,t121134_ok]
  decide +kernel
def t47910 : CertTree := (.dual 10003 [(357,p 0x990628d1483122082),(1072,p 0x88e628d1483122082),(357,p 0xd18c50a1082),(357,p 0xa1082)] [])
theorem t47910_ok : checkTreeNode 12 85 10 [1,0,2,0,4,0,7,6,9,5,3] [] [] t47910 = true := by
  decide +kernel
def t47909 : CertTree := (.conflictDup 4 6 6 8)
theorem t47909_ok : checkTreeNode 12 85 10 [1,0,2,0,4,9,7,6,0,5,3] [] [] t47909 = true := by
  decide +kernel
def t47908 : CertTree := (.conflictDup 3 5 6 8)
theorem t47908_ok : checkTreeNode 12 85 10 [1,0,2,9,4,0,7,6,0,5,3] [] [] t47908 = true := by
  decide +kernel
def t47907 : CertTree := (.advance 0 2 t83887)
theorem t47907_ok : checkTreeNode 12 85 10 [1,9,2,0,4,0,7,6,0,5,3] [] [] t47907 = true := by
  dsimp only [t47907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83887_ok]
  decide +kernel
def t47906 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t47906_ok : checkTreeNode 12 85 10 [1,0,2,0,4,0,7,6,0,5,3] [9] [] t47906 = true := by
  decide +kernel
def t47905 : CertTree := (.dual 10001 [(833,p 0x1120e60e728d14830e1882),(625,p 0x1120e60e728b14830e1882),(834,p 0x88e730b14830e1882),(208,p 0x1ce70e1882)] [])
theorem t47905_ok : checkTreeNode 12 85 10 [1,0,2,0,4,7,0,6,9,5,3] [] [] t47905 = true := by
  decide +kernel
def t47904 : CertTree := (.branch false t83883 [(1,t83884),(3,t83885),(8,t83886)])
theorem t47904_ok : checkTreeNode 12 85 10 [1,0,2,0,4,7,9,6,0,5,3] [] [] t47904 = true := by
  dsimp only [t47904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83883_ok,t83884_ok,t83885_ok,t83886_ok]
  decide +kernel
def t47903 : CertTree := (.conflictDup 2 4 4 6)
theorem t47903_ok : checkTreeNode 12 85 10 [1,0,2,9,4,7,0,6,0,5,3] [] [] t47903 = true := by
  decide +kernel
def t47902 : CertTree := (.conflictDup 1 3 4 6)
theorem t47902_ok : checkTreeNode 12 85 10 [1,9,2,0,4,7,0,6,0,5,3] [] [] t47902 = true := by
  decide +kernel
def t47901 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t47901_ok : checkTreeNode 12 85 10 [1,0,2,0,4,7,0,6,0,5,3] [9] [] t47901 = true := by
  decide +kernel
def t47900 : CertTree := (.dual 10003 [(357,p 0x990628d1483122082),(1072,p 0x88e628d1483122082),(357,p 0xd18c50a1082),(357,p 0xa1082)] [])
theorem t47900_ok : checkTreeNode 12 85 10 [1,0,2,0,4,0,6,7,9,5,3] [] [] t47900 = true := by
  decide +kernel
def t47899 : CertTree := (.conflictDup 4 6 6 8)
theorem t47899_ok : checkTreeNode 12 85 10 [1,0,2,0,4,9,6,7,0,5,3] [] [] t47899 = true := by
  decide +kernel
def t47898 : CertTree := (.conflictDup 3 5 6 8)
theorem t47898_ok : checkTreeNode 12 85 10 [1,0,2,9,4,0,6,7,0,5,3] [] [] t47898 = true := by
  decide +kernel
def t47897 : CertTree := (.advance 0 2 t83882)
theorem t47897_ok : checkTreeNode 12 85 10 [1,9,2,0,4,0,6,7,0,5,3] [] [] t47897 = true := by
  dsimp only [t47897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83882_ok]
  decide +kernel
def t47896 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t47896_ok : checkTreeNode 12 85 10 [1,0,2,0,4,0,6,7,0,5,3] [9] [] t47896 = true := by
  decide +kernel
def t47895 : CertTree := (.conflictDup 4 7 8 11)
theorem t47895_ok : checkTreeNode 12 85 10 [1,0,2,0,4,7,6,0,9,5,3] [] [] t47895 = true := by
  decide +kernel
def t47894 : CertTree := (.dual 10004 [(556,p 0x5cb4a05a4e2d2614929120831a3082),(277,p 0xb94940b14830e1882),(834,p 0x25290e1882)] [])
theorem t47894_ok : checkTreeNode 12 85 10 [1,0,2,0,4,7,6,9,0,5,3] [] [] t47894 = true := by
  decide +kernel
def t47893 : CertTree := (.conflictDup 3 5 5 7)
theorem t47893_ok : checkTreeNode 12 85 10 [1,0,2,9,4,7,6,0,0,5,3] [] [] t47893 = true := by
  decide +kernel
def t47892 : CertTree := (.conflictDup 1 3 4 6)
theorem t47892_ok : checkTreeNode 12 85 10 [1,9,2,0,4,7,6,0,0,5,3] [] [] t47892 = true := by
  decide +kernel
def t47891 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t47891_ok : checkTreeNode 12 85 10 [1,0,2,0,4,7,6,0,0,5,3] [9] [] t47891 = true := by
  decide +kernel
def t47890 : CertTree := (.dual 10001 [(833,p 0x1120e60e728d14830e1882),(625,p 0x1120e60e728b14830e1882),(834,p 0x88e730b14830e1882),(208,p 0x1ce70e1882)] [])
theorem t47890_ok : checkTreeNode 12 85 10 [1,0,2,0,4,6,0,7,9,5,3] [] [] t47890 = true := by
  decide +kernel
def t47889 : CertTree := (.advance 4 6 t83881)
theorem t47889_ok : checkTreeNode 12 85 10 [1,0,2,0,4,6,9,7,0,5,3] [] [] t47889 = true := by
  dsimp only [t47889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83881_ok]
  decide +kernel
def t47888 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t47888_ok : checkTreeNode 12 85 10 [1,0,2,9,4,6,0,7,0,5,3] [] [] t47888 = true := by
  decide +kernel
def t47887 : CertTree := (.conflictDup 0 2 4 6)
theorem t47887_ok : checkTreeNode 12 85 10 [1,9,2,0,4,6,0,7,0,5,3] [] [] t47887 = true := by
  decide +kernel
def t47886 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t47886_ok : checkTreeNode 12 85 10 [1,0,2,0,4,6,0,7,0,5,3] [9] [] t47886 = true := by
  decide +kernel
def t47885 : CertTree := (.conflictDup 4 7 8 11)
theorem t47885_ok : checkTreeNode 12 85 10 [1,0,2,0,4,6,7,0,9,5,3] [] [] t47885 = true := by
  decide +kernel
def t47884 : CertTree := (.dual 10004 [(556,p 0x5cb4a05a4e2d2614929120831a3082),(277,p 0xb94940b14830e1882),(834,p 0x25290e1882)] [])
theorem t47884_ok : checkTreeNode 12 85 10 [1,0,2,0,4,6,7,9,0,5,3] [] [] t47884 = true := by
  decide +kernel
def t47883 : CertTree := (.conflictDup 3 5 5 7)
theorem t47883_ok : checkTreeNode 12 85 10 [1,0,2,9,4,6,7,0,0,5,3] [] [] t47883 = true := by
  decide +kernel
def t47882 : CertTree := (.conflictDup 0 2 4 6)
theorem t47882_ok : checkTreeNode 12 85 10 [1,9,2,0,4,6,7,0,0,5,3] [] [] t47882 = true := by
  decide +kernel
def t47881 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t47881_ok : checkTreeNode 12 85 10 [1,0,2,0,4,6,7,0,0,5,3] [9] [] t47881 = true := by
  decide +kernel
def t24498 : CertTree := (.branch false t47906 [(1,t47907),(3,t47908),(5,t47909),(8,t47910)])
theorem t24498_ok : checkTreeNode 12 85 9 [1,0,2,0,4,0,7,6,0,5,3] [] [] t24498 = true := by
  dsimp only [t24498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47906_ok,t47907_ok,t47908_ok,t47909_ok,t47910_ok]
  decide +kernel
def t24497 : CertTree := (.branch false t47901 [(1,t47902),(3,t47903),(6,t47904),(8,t47905)])
theorem t24497_ok : checkTreeNode 12 85 9 [1,0,2,0,4,7,0,6,0,5,3] [] [] t24497 = true := by
  dsimp only [t24497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47901_ok,t47902_ok,t47903_ok,t47904_ok,t47905_ok]
  decide +kernel
def t24496 : CertTree := (.branch false t47896 [(1,t47897),(3,t47898),(5,t47899),(8,t47900)])
theorem t24496_ok : checkTreeNode 12 85 9 [1,0,2,0,4,0,6,7,0,5,3] [] [] t24496 = true := by
  dsimp only [t24496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47896_ok,t47897_ok,t47898_ok,t47899_ok,t47900_ok]
  decide +kernel
def t24495 : CertTree := (.branch false t47891 [(1,t47892),(3,t47893),(7,t47894),(8,t47895)])
theorem t24495_ok : checkTreeNode 12 85 9 [1,0,2,0,4,7,6,0,0,5,3] [] [] t24495 = true := by
  dsimp only [t24495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47891_ok,t47892_ok,t47893_ok,t47894_ok,t47895_ok]
  decide +kernel
def t24494 : CertTree := (.branch false t47886 [(1,t47887),(3,t47888),(6,t47889),(8,t47890)])
theorem t24494_ok : checkTreeNode 12 85 9 [1,0,2,0,4,6,0,7,0,5,3] [] [] t24494 = true := by
  dsimp only [t24494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47886_ok,t47887_ok,t47888_ok,t47889_ok,t47890_ok]
  decide +kernel
def t24493 : CertTree := (.branch false t47881 [(1,t47882),(3,t47883),(7,t47884),(8,t47885)])
theorem t24493_ok : checkTreeNode 12 85 9 [1,0,2,0,4,6,7,0,0,5,3] [] [] t24493 = true := by
  dsimp only [t24493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47881_ok,t47882_ok,t47883_ok,t47884_ok,t47885_ok]
  decide +kernel
def t24492 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24492_ok : checkTreeNode 12 85 9 [1,0,2,0,4,0,7,5,8,6,3] [] [] t24492 = true := by
  decide +kernel
def t24491 : CertTree := (.conflictDup 4 6 6 8)
theorem t24491_ok : checkTreeNode 12 85 9 [1,0,2,0,4,8,7,5,0,6,3] [] [] t24491 = true := by
  decide +kernel
def t24490 : CertTree := (.conflictDup 3 5 6 8)
theorem t24490_ok : checkTreeNode 12 85 9 [1,0,2,8,4,0,7,5,0,6,3] [] [] t24490 = true := by
  decide +kernel
def t24489 : CertTree := (.conflictDup 0 2 9 11)
theorem t24489_ok : checkTreeNode 12 85 9 [1,8,2,0,4,0,7,5,0,6,3] [] [] t24489 = true := by
  decide +kernel
def t24488 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24488_ok : checkTreeNode 12 85 9 [1,0,2,0,4,0,7,5,0,6,3] [8] [] t24488 = true := by
  decide +kernel
def t24487 : CertTree := (.dual 4 [(1,p 0x111ce60e728b14830e1882)] [])
theorem t24487_ok : checkTreeNode 12 85 9 [1,0,2,0,4,7,0,5,8,6,3] [] [] t24487 = true := by
  decide +kernel
def t24486 : CertTree := (.dual 4 [(1,p 0xb92940b14830e1882)] [])
theorem t24486_ok : checkTreeNode 12 85 9 [1,0,2,0,4,7,8,5,0,6,3] [] [] t24486 = true := by
  decide +kernel
def t24485 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t24485_ok : checkTreeNode 12 85 9 [1,0,2,8,4,7,0,5,0,6,3] [] [] t24485 = true := by
  decide +kernel
def t24484 : CertTree := (.conflictDup 0 2 9 11)
theorem t24484_ok : checkTreeNode 12 85 9 [1,8,2,0,4,7,0,5,0,6,3] [] [] t24484 = true := by
  decide +kernel
def t24483 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t24483_ok : checkTreeNode 12 85 9 [1,0,2,0,4,7,0,5,0,6,3] [8] [] t24483 = true := by
  decide +kernel
def t24482 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24482_ok : checkTreeNode 12 85 9 [1,0,2,0,4,0,6,5,8,7,3] [] [] t24482 = true := by
  decide +kernel
def t24481 : CertTree := (.dual 4 [(1,p 0xb92940b14830e1882)] [])
theorem t24481_ok : checkTreeNode 12 85 9 [1,0,2,0,4,8,6,5,0,7,3] [] [] t24481 = true := by
  decide +kernel
def t24480 : CertTree := (.conflictDup 2 4 9 11)
theorem t24480_ok : checkTreeNode 12 85 9 [1,0,2,8,4,0,6,5,0,7,3] [] [] t24480 = true := by
  decide +kernel
def t24479 : CertTree := (.conflictDup 1 3 9 11)
theorem t24479_ok : checkTreeNode 12 85 9 [1,8,2,0,4,0,6,5,0,7,3] [] [] t24479 = true := by
  decide +kernel
def t24478 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24478_ok : checkTreeNode 12 85 9 [1,0,2,0,4,0,6,5,0,7,3] [8] [] t24478 = true := by
  decide +kernel
def t24477 : CertTree := (.dual 10001 [(263,p 0x990628f1883162882),(790,p 0x88e628d1483122082),(789,p 0x1e318a14840e1882)] [])
theorem t24477_ok : checkTreeNode 12 85 9 [1,0,2,0,4,0,5,7,8,6,3] [] [] t24477 = true := by
  decide +kernel
def t24476 : CertTree := (.conflictDup 4 6 6 8)
theorem t24476_ok : checkTreeNode 12 85 9 [1,0,2,0,4,8,5,7,0,6,3] [] [] t24476 = true := by
  decide +kernel
def t24475 : CertTree := (.conflictDup 3 5 6 8)
theorem t24475_ok : checkTreeNode 12 85 9 [1,0,2,8,4,0,5,7,0,6,3] [] [] t24475 = true := by
  decide +kernel
def t24474 : CertTree := (.conflictDup 0 2 9 11)
theorem t24474_ok : checkTreeNode 12 85 9 [1,8,2,0,4,0,5,7,0,6,3] [] [] t24474 = true := by
  decide +kernel
def t24473 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24473_ok : checkTreeNode 12 85 9 [1,0,2,0,4,0,5,7,0,6,3] [8] [] t24473 = true := by
  decide +kernel
def t24472 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24472_ok : checkTreeNode 12 85 9 [1,0,2,0,4,0,5,6,8,7,3] [] [] t24472 = true := by
  decide +kernel
def t24471 : CertTree := (.dual 10006 [(179,p 0x5cb4a05a4e2d2614929120831e3882),(357,p 0x2e5a502d2714930f1c83162882),(1071,p 0x16948910830e1882),(179,p 0x14948910830e1882)] [])
theorem t24471_ok : checkTreeNode 12 85 9 [1,0,2,0,4,8,5,6,0,7,3] [] [] t24471 = true := by
  decide +kernel
def t24470 : CertTree := (.conflictDup 2 4 9 11)
theorem t24470_ok : checkTreeNode 12 85 9 [1,0,2,8,4,0,5,6,0,7,3] [] [] t24470 = true := by
  decide +kernel
def t24469 : CertTree := (.conflictDup 1 3 9 11)
theorem t24469_ok : checkTreeNode 12 85 9 [1,8,2,0,4,0,5,6,0,7,3] [] [] t24469 = true := by
  decide +kernel
def t24468 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24468_ok : checkTreeNode 12 85 9 [1,0,2,0,4,0,5,6,0,7,3] [8] [] t24468 = true := by
  decide +kernel
def t24467 : CertTree := (.dual 4 [(1,p 0x111ce60e728b14830e1882)] [])
theorem t24467_ok : checkTreeNode 12 85 9 [1,0,2,0,4,5,0,8,6,7,3] [] [] t24467 = true := by
  decide +kernel
def t24466 : CertTree := (.conflictDup 5 7 8 10)
theorem t24466_ok : checkTreeNode 12 85 9 [1,0,2,0,4,5,8,0,6,7,3] [] [] t24466 = true := by
  decide +kernel
def t24465 : CertTree := (.conflictDup 2 4 9 11)
theorem t24465_ok : checkTreeNode 12 85 9 [1,0,2,8,4,5,0,0,6,7,3] [] [] t24465 = true := by
  decide +kernel
def t24464 : CertTree := (.conflictDup 1 3 9 11)
theorem t24464_ok : checkTreeNode 12 85 9 [1,8,2,0,4,5,0,0,6,7,3] [] [] t24464 = true := by
  decide +kernel
def t24463 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t24463_ok : checkTreeNode 12 85 9 [1,0,2,0,4,5,0,0,6,7,3] [8] [] t24463 = true := by
  decide +kernel
def t24462 : CertTree := (.dual 4 [(1,p 0x111ce60e728b14830e1882)] [])
theorem t24462_ok : checkTreeNode 12 85 9 [1,0,2,0,4,5,0,6,8,7,3] [] [] t24462 = true := by
  decide +kernel
def t24461 : CertTree := (.dual 10006 [(179,p 0x5cb4a05a4e2d2614929120831e3882),(357,p 0x2e5a502d2714930f1c83162882),(1071,p 0x16948910830e1882),(179,p 0x14948910830e1882)] [])
theorem t24461_ok : checkTreeNode 12 85 9 [1,0,2,0,4,5,8,6,0,7,3] [] [] t24461 = true := by
  decide +kernel
def t24460 : CertTree := (.conflictDup 2 4 9 11)
theorem t24460_ok : checkTreeNode 12 85 9 [1,0,2,8,4,5,0,6,0,7,3] [] [] t24460 = true := by
  decide +kernel
def t24459 : CertTree := (.conflictDup 1 3 9 11)
theorem t24459_ok : checkTreeNode 12 85 9 [1,8,2,0,4,5,0,6,0,7,3] [] [] t24459 = true := by
  decide +kernel
def t24458 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t24458_ok : checkTreeNode 12 85 9 [1,0,2,0,4,5,0,6,0,7,3] [8] [] t24458 = true := by
  decide +kernel
def t11745 : CertTree := (.dual 9999 [(1111,p 0x2688e628d1483122082),(278,p 0x2688e628b14830e1882),(555,p 0x89e318a14840e1882)] [])
theorem t11745_ok : checkTreeNode 12 85 8 [1,0,2,0,4,0,0,6,7,5,3] [] [] t11745 = true := by
  decide +kernel
def t11744 : CertTree := (.advance 9 11 t24498)
theorem t11744_ok : checkTreeNode 12 85 8 [1,0,2,0,4,0,7,6,0,5,3] [] [] t11744 = true := by
  dsimp only [t11744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24498_ok]
  decide +kernel
def t11743 : CertTree := (.advance 9 11 t24497)
theorem t11743_ok : checkTreeNode 12 85 8 [1,0,2,0,4,7,0,6,0,5,3] [] [] t11743 = true := by
  dsimp only [t11743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24497_ok]
  decide +kernel
def t11742 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t11742_ok : checkTreeNode 12 85 8 [1,0,2,7,4,0,0,6,0,5,3] [] [] t11742 = true := by
  decide +kernel
def t11741 : CertTree := (.conflictDup 0 2 9 11)
theorem t11741_ok : checkTreeNode 12 85 8 [1,7,2,0,4,0,0,6,0,5,3] [] [] t11741 = true := by
  decide +kernel
def t11740 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t11740_ok : checkTreeNode 12 85 8 [1,0,2,0,4,0,0,6,0,5,3] [7] [] t11740 = true := by
  decide +kernel
def t11739 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t11739_ok : checkTreeNode 12 85 8 [1,0,2,0,4,0,6,0,7,5,3] [] [] t11739 = true := by
  decide +kernel
def t11738 : CertTree := (.advance 9 11 t24496)
theorem t11738_ok : checkTreeNode 12 85 8 [1,0,2,0,4,0,6,7,0,5,3] [] [] t11738 = true := by
  dsimp only [t11738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24496_ok]
  decide +kernel
def t11737 : CertTree := (.advance 9 11 t24495)
theorem t11737_ok : checkTreeNode 12 85 8 [1,0,2,0,4,7,6,0,0,5,3] [] [] t11737 = true := by
  dsimp only [t11737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24495_ok]
  decide +kernel
def t11736 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t11736_ok : checkTreeNode 12 85 8 [1,0,2,7,4,0,6,0,0,5,3] [] [] t11736 = true := by
  decide +kernel
def t11735 : CertTree := (.conflictDup 0 2 9 11)
theorem t11735_ok : checkTreeNode 12 85 8 [1,7,2,0,4,0,6,0,0,5,3] [] [] t11735 = true := by
  decide +kernel
def t11734 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t11734_ok : checkTreeNode 12 85 8 [1,0,2,0,4,0,6,0,0,5,3] [7] [] t11734 = true := by
  decide +kernel
def t11733 : CertTree := (.dual 4 [(1,p 0x5511ce60e728b14830e1882)] [])
theorem t11733_ok : checkTreeNode 12 85 8 [1,0,2,0,4,6,0,0,7,5,3] [] [] t11733 = true := by
  decide +kernel
def t11732 : CertTree := (.advance 9 11 t24494)
theorem t11732_ok : checkTreeNode 12 85 8 [1,0,2,0,4,6,0,7,0,5,3] [] [] t11732 = true := by
  dsimp only [t11732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24494_ok]
  decide +kernel
def t11731 : CertTree := (.advance 9 11 t24493)
theorem t11731_ok : checkTreeNode 12 85 8 [1,0,2,0,4,6,7,0,0,5,3] [] [] t11731 = true := by
  dsimp only [t11731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24493_ok]
  decide +kernel
def t11730 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t11730_ok : checkTreeNode 12 85 8 [1,0,2,7,4,6,0,0,0,5,3] [] [] t11730 = true := by
  decide +kernel
def t11729 : CertTree := (.conflictDup 0 2 9 11)
theorem t11729_ok : checkTreeNode 12 85 8 [1,7,2,0,4,6,0,0,0,5,3] [] [] t11729 = true := by
  decide +kernel
def t11728 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t11728_ok : checkTreeNode 12 85 8 [1,0,2,0,4,6,0,0,0,5,3] [7] [] t11728 = true := by
  decide +kernel
def t11727 : CertTree := (.conflictDup 4 6 9 11)
theorem t11727_ok : checkTreeNode 12 85 8 [1,0,2,0,4,6,0,0,5,7,3] [] [] t11727 = true := by
  decide +kernel
def t11726 : CertTree := (.dual 10002 [(1061,p 0x172d4916a41320e610728d1883122082),(151,p 0x172d4916a41320e610728d18830e1882),(152,p 0x172d4916a41320e60e728b14830e1882),(606,p 0x2e52921ce70e1882)] [])
theorem t11726_ok : checkTreeNode 12 85 8 [1,0,2,0,4,6,0,7,5,0,3] [] [] t11726 = true := by
  decide +kernel
def t11725 : CertTree := (.dual 10006 [(111,p 0x172d492e5a0e2d0616828f1c831a3082),(445,p 0x172d492e520e250612828f1c831a3082),(1111,p 0x5cb524990838910830e1882)] [])
theorem t11725_ok : checkTreeNode 12 85 8 [1,0,2,0,4,6,7,0,5,0,3] [] [] t11725 = true := by
  decide +kernel
def t11724 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t11724_ok : checkTreeNode 12 85 8 [1,0,2,7,4,6,0,0,5,0,3] [] [] t11724 = true := by
  decide +kernel
def t11723 : CertTree := (.conflictDup 0 3 4 6)
theorem t11723_ok : checkTreeNode 12 85 8 [1,7,2,0,4,6,0,0,5,0,3] [] [] t11723 = true := by
  decide +kernel
def t11722 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t11722_ok : checkTreeNode 12 85 8 [1,0,2,0,4,6,0,0,5,0,3] [7] [] t11722 = true := by
  decide +kernel
def t11721 : CertTree := (.dual 9999 [(1111,p 0x2688e628d1483122082),(278,p 0x2688e628b14830e1882),(555,p 0x89e318a14840e1882)] [])
theorem t11721_ok : checkTreeNode 12 85 8 [1,0,2,0,4,0,0,5,7,6,3] [] [] t11721 = true := by
  decide +kernel
def t11720 : CertTree := (.branch false t24488 [(1,t24489),(3,t24490),(5,t24491),(8,t24492)])
theorem t11720_ok : checkTreeNode 12 85 8 [1,0,2,0,4,0,7,5,0,6,3] [] [] t11720 = true := by
  dsimp only [t11720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24488_ok,t24489_ok,t24490_ok,t24491_ok,t24492_ok]
  decide +kernel
def t11719 : CertTree := (.branch false t24483 [(1,t24484),(3,t24485),(6,t24486),(8,t24487)])
theorem t11719_ok : checkTreeNode 12 85 8 [1,0,2,0,4,7,0,5,0,6,3] [] [] t11719 = true := by
  dsimp only [t11719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24483_ok,t24484_ok,t24485_ok,t24486_ok,t24487_ok]
  decide +kernel
def t11718 : CertTree := (.conflictDup 2 4 9 11)
theorem t11718_ok : checkTreeNode 12 85 8 [1,0,2,7,4,0,0,5,0,6,3] [] [] t11718 = true := by
  decide +kernel
def t11717 : CertTree := (.conflictDup 1 3 9 11)
theorem t11717_ok : checkTreeNode 12 85 8 [1,7,2,0,4,0,0,5,0,6,3] [] [] t11717 = true := by
  decide +kernel
def t11716 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t11716_ok : checkTreeNode 12 85 8 [1,0,2,0,4,0,0,5,0,6,3] [7] [] t11716 = true := by
  decide +kernel
def t11715 : CertTree := (.branch false t24478 [(1,t24479),(3,t24480),(5,t24481),(8,t24482)])
theorem t11715_ok : checkTreeNode 12 85 8 [1,0,2,0,4,0,6,5,0,7,3] [] [] t11715 = true := by
  dsimp only [t11715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24478_ok,t24479_ok,t24480_ok,t24481_ok,t24482_ok]
  decide +kernel
def t11714 : CertTree := (.dual 10000 [(117,p 0x172d4916a40b51c990628f1c83162882),(430,p 0x172d4916a40b51c990628f1883162882),(117,p 0x172d4916a40b51c890628f1883162882),(78,p 0x172d4916a40b51c88e628b1483122082),(860,p 0x5cb52478c628910830e1882),(195,p 0x2d4a0e630910830e1882),(234,p 0x5294)] [])
theorem t11714_ok : checkTreeNode 12 85 8 [1,0,2,0,4,0,6,5,7,0,3] [] [] t11714 = true := by
  decide +kernel
def t11713 : CertTree := (.conflictDup 4 6 6 8)
theorem t11713_ok : checkTreeNode 12 85 8 [1,0,2,0,4,7,6,5,0,0,3] [] [] t11713 = true := by
  decide +kernel
def t11712 : CertTree := (.conflictDup 3 5 6 8)
theorem t11712_ok : checkTreeNode 12 85 8 [1,0,2,7,4,0,6,5,0,0,3] [] [] t11712 = true := by
  decide +kernel
def t11711 : CertTree := (.dual 9 [(1,p 0x175cb4a04a4e44831468a41852082902),(2,p 0x5494a4318c)] [])
theorem t11711_ok : checkTreeNode 12 85 8 [1,7,2,0,4,0,6,5,0,0,3] [] [] t11711 = true := by
  decide +kernel
def t11710 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t11710_ok : checkTreeNode 12 85 8 [1,0,2,0,4,0,6,5,0,0,3] [7] [] t11710 = true := by
  decide +kernel
def t11709 : CertTree := (.conflictDup 4 6 9 11)
theorem t11709_ok : checkTreeNode 12 85 8 [1,0,2,0,4,6,0,5,0,7,3] [] [] t11709 = true := by
  decide +kernel
def t11708 : CertTree := (.dual 10002 [(1061,p 0x172d4916a41320e610728d1883122082),(151,p 0x172d4916a41320e610728d18830e1882),(152,p 0x172d4916a41320e60e728b14830e1882),(606,p 0x2e52921ce70e1882)] [])
theorem t11708_ok : checkTreeNode 12 85 8 [1,0,2,0,4,6,0,5,7,0,3] [] [] t11708 = true := by
  decide +kernel
def t11707 : CertTree := (.dual 40 [(1,p 0x175cb4a05a4e2d2614929120831e3882),(2,p 0x5d72d2812938d1483122082),(4,p 0x2e5a5214840e1882)] [])
theorem t11707_ok : checkTreeNode 12 85 8 [1,0,2,0,4,6,7,5,0,0,3] [] [] t11707 = true := by
  decide +kernel
def t11706 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t11706_ok : checkTreeNode 12 85 8 [1,0,2,7,4,6,0,5,0,0,3] [] [] t11706 = true := by
  decide +kernel
def t11705 : CertTree := (.conflictDup 0 3 4 6)
theorem t11705_ok : checkTreeNode 12 85 8 [1,7,2,0,4,6,0,5,0,0,3] [] [] t11705 = true := by
  decide +kernel
def t11704 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t11704_ok : checkTreeNode 12 85 8 [1,0,2,0,4,6,0,5,0,0,3] [7] [] t11704 = true := by
  decide +kernel
def t11703 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t11703_ok : checkTreeNode 12 85 8 [1,0,2,0,4,0,5,0,7,6,3] [] [] t11703 = true := by
  decide +kernel
def t11702 : CertTree := (.branch false t24473 [(1,t24474),(3,t24475),(5,t24476),(8,t24477)])
theorem t11702_ok : checkTreeNode 12 85 8 [1,0,2,0,4,0,5,7,0,6,3] [] [] t11702 = true := by
  dsimp only [t11702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24473_ok,t24474_ok,t24475_ok,t24476_ok,t24477_ok]
  decide +kernel
def t11701 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0x2e890838910830e1882)] [])
theorem t11701_ok : checkTreeNode 12 85 8 [1,0,2,0,4,7,5,0,0,6,3] [] [] t11701 = true := by
  decide +kernel
def t11700 : CertTree := (.conflictDup 2 4 9 11)
theorem t11700_ok : checkTreeNode 12 85 8 [1,0,2,7,4,0,5,0,0,6,3] [] [] t11700 = true := by
  decide +kernel
def t11699 : CertTree := (.conflictDup 1 3 9 11)
theorem t11699_ok : checkTreeNode 12 85 8 [1,7,2,0,4,0,5,0,0,6,3] [] [] t11699 = true := by
  decide +kernel
def t11698 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t11698_ok : checkTreeNode 12 85 8 [1,0,2,0,4,0,5,0,0,6,3] [7] [] t11698 = true := by
  decide +kernel
def t11697 : CertTree := (.branch false t24468 [(1,t24469),(3,t24470),(5,t24471),(8,t24472)])
theorem t11697_ok : checkTreeNode 12 85 8 [1,0,2,0,4,0,5,6,0,7,3] [] [] t11697 = true := by
  dsimp only [t11697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24468_ok,t24469_ok,t24470_ok,t24471_ok,t24472_ok]
  decide +kernel
def t11696 : CertTree := (.dual 10000 [(117,p 0x172d4916a40b51c990628f1c83162882),(430,p 0x172d4916a40b51c990628f1883162882),(117,p 0x172d4916a40b51c890628f1883162882),(78,p 0x172d4916a40b51c88e628b1483122082),(860,p 0x5cb52478c628910830e1882),(195,p 0x2d4a0e630910830e1882),(234,p 0x5294)] [])
theorem t11696_ok : checkTreeNode 12 85 8 [1,0,2,0,4,0,5,6,7,0,3] [] [] t11696 = true := by
  decide +kernel
def t11695 : CertTree := (.conflictDup 4 6 6 8)
theorem t11695_ok : checkTreeNode 12 85 8 [1,0,2,0,4,7,5,6,0,0,3] [] [] t11695 = true := by
  decide +kernel
def t11694 : CertTree := (.conflictDup 3 5 6 8)
theorem t11694_ok : checkTreeNode 12 85 8 [1,0,2,7,4,0,5,6,0,0,3] [] [] t11694 = true := by
  decide +kernel
def t11693 : CertTree := (.dual 9 [(1,p 0x175cb4a04a4e44831468a41852082902),(2,p 0x5494a4318c)] [])
theorem t11693_ok : checkTreeNode 12 85 8 [1,7,2,0,4,0,5,6,0,0,3] [] [] t11693 = true := by
  decide +kernel
def t11692 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t11692_ok : checkTreeNode 12 85 8 [1,0,2,0,4,0,5,6,0,0,3] [7] [] t11692 = true := by
  decide +kernel
def t11691 : CertTree := (.branch false t24463 [(1,t24464),(3,t24465),(6,t24466),(7,t24467)])
theorem t11691_ok : checkTreeNode 12 85 8 [1,0,2,0,4,5,0,0,6,7,3] [] [] t11691 = true := by
  dsimp only [t11691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24463_ok,t24464_ok,t24465_ok,t24466_ok,t24467_ok]
  decide +kernel
def t11690 : CertTree := (.dual 10002 [(1061,p 0x172d4916a41320e610728d1883122082),(151,p 0x172d4916a41320e610728d18830e1882),(152,p 0x172d4916a41320e60e728b14830e1882),(606,p 0x2e52921ce70e1882)] [])
theorem t11690_ok : checkTreeNode 12 85 8 [1,0,2,0,4,5,0,7,6,0,3] [] [] t11690 = true := by
  decide +kernel
def t11689 : CertTree := (.dual 10006 [(111,p 0x172d492e5a0e2d0616828f1c831a3082),(445,p 0x172d492e520e250612828f1c831a3082),(1111,p 0x5cb524990838910830e1882)] [])
theorem t11689_ok : checkTreeNode 12 85 8 [1,0,2,0,4,5,7,0,6,0,3] [] [] t11689 = true := by
  decide +kernel
def t11688 : CertTree := (.conflictDup 2 4 4 6)
theorem t11688_ok : checkTreeNode 12 85 8 [1,0,2,7,4,5,0,0,6,0,3] [] [] t11688 = true := by
  decide +kernel
def t11687 : CertTree := (.conflictDup 1 3 4 6)
theorem t11687_ok : checkTreeNode 12 85 8 [1,7,2,0,4,5,0,0,6,0,3] [] [] t11687 = true := by
  decide +kernel
def t11686 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t11686_ok : checkTreeNode 12 85 8 [1,0,2,0,4,5,0,0,6,0,3] [7] [] t11686 = true := by
  decide +kernel
def t11685 : CertTree := (.branch false t24458 [(1,t24459),(3,t24460),(6,t24461),(8,t24462)])
theorem t11685_ok : checkTreeNode 12 85 8 [1,0,2,0,4,5,0,6,0,7,3] [] [] t11685 = true := by
  dsimp only [t11685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24458_ok,t24459_ok,t24460_ok,t24461_ok,t24462_ok]
  decide +kernel
def t11684 : CertTree := (.dual 10002 [(1061,p 0x172d4916a41320e610728d1883122082),(151,p 0x172d4916a41320e610728d18830e1882),(152,p 0x172d4916a41320e60e728b14830e1882),(606,p 0x2e52921ce70e1882)] [])
theorem t11684_ok : checkTreeNode 12 85 8 [1,0,2,0,4,5,0,6,7,0,3] [] [] t11684 = true := by
  decide +kernel
def t11683 : CertTree := (.dual 9998 [(294,p 0x175cb4a05a4e29261492911c831a3082),(294,p 0x175cb4a0524e252612928f18831a3082),(588,p 0xbae4a5018840e1882),(883,p 0x1725290a1082),(882,p 0x5294)] [])
theorem t11683_ok : checkTreeNode 12 85 8 [1,0,2,0,4,5,7,6,0,0,3] [] [] t11683 = true := by
  decide +kernel
def t11682 : CertTree := (.conflictDup 2 4 4 6)
theorem t11682_ok : checkTreeNode 12 85 8 [1,0,2,7,4,5,0,6,0,0,3] [] [] t11682 = true := by
  decide +kernel
def t11681 : CertTree := (.conflictDup 1 3 4 6)
theorem t11681_ok : checkTreeNode 12 85 8 [1,7,2,0,4,5,0,6,0,0,3] [] [] t11681 = true := by
  decide +kernel
def t11680 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t11680_ok : checkTreeNode 12 85 8 [1,0,2,0,4,5,0,6,0,0,3] [7] [] t11680 = true := by
  decide +kernel
def t4806 : CertTree := (.dual 4 [(1,p 0xaa278e628b14830e1882)] [])
theorem t4806_ok : checkTreeNode 12 85 7 [1,0,2,0,4,0,0,0,6,5,3] [] [] t4806 = true := by
  decide +kernel
def t4805 : CertTree := (.branch false t11740 [(1,t11741),(3,t11742),(5,t11743),(6,t11744),(8,t11745)])
theorem t4805_ok : checkTreeNode 12 85 7 [1,0,2,0,4,0,0,6,0,5,3] [] [] t4805 = true := by
  dsimp only [t4805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11740_ok,t11741_ok,t11742_ok,t11743_ok,t11744_ok,t11745_ok]
  decide +kernel
def t4804 : CertTree := (.branch false t11734 [(1,t11735),(3,t11736),(5,t11737),(7,t11738),(8,t11739)])
theorem t4804_ok : checkTreeNode 12 85 7 [1,0,2,0,4,0,6,0,0,5,3] [] [] t4804 = true := by
  dsimp only [t4804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11734_ok,t11735_ok,t11736_ok,t11737_ok,t11738_ok,t11739_ok]
  decide +kernel
def t4803 : CertTree := (.branch false t11728 [(1,t11729),(3,t11730),(6,t11731),(7,t11732),(8,t11733)])
theorem t4803_ok : checkTreeNode 12 85 7 [1,0,2,0,4,6,0,0,0,5,3] [] [] t4803 = true := by
  dsimp only [t4803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11728_ok,t11729_ok,t11730_ok,t11731_ok,t11732_ok,t11733_ok]
  decide +kernel
def t4802 : CertTree := (.conflictDup 2 4 9 11)
theorem t4802_ok : checkTreeNode 12 85 7 [1,0,2,6,4,0,0,0,0,5,3] [] [] t4802 = true := by
  decide +kernel
def t4801 : CertTree := (.conflictDup 1 3 9 11)
theorem t4801_ok : checkTreeNode 12 85 7 [1,6,2,0,4,0,0,0,0,5,3] [] [] t4801 = true := by
  decide +kernel
def t4800 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t4800_ok : checkTreeNode 12 85 7 [1,0,2,0,4,0,0,0,0,5,3] [6] [] t4800 = true := by
  decide +kernel
def t4799 : CertTree := (.dual 4 [(1,p 0xaa278e628b14830e1882)] [])
theorem t4799_ok : checkTreeNode 12 85 7 [1,0,2,0,4,0,0,0,5,6,3] [] [] t4799 = true := by
  decide +kernel
def t4798 : CertTree := (.dual 10002 [(106,p 0x2e5a922d482a992628d1883162882),(1064,p 0x2e5a922d482688e628d1483122082),(373,p 0x2e5a922d482688e628b14830e1882),(319,p 0x5a943cd18c50e1882)] [])
theorem t4798_ok : checkTreeNode 12 85 7 [1,0,2,0,4,0,0,6,5,0,3] [] [] t4798 = true := by
  decide +kernel
def t4797 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t4797_ok : checkTreeNode 12 85 7 [1,0,2,0,4,0,6,0,5,0,3] [] [] t4797 = true := by
  decide +kernel
def t4796 : CertTree := (.branch false t11722 [(1,t11723),(3,t11724),(6,t11725),(7,t11726),(9,t11727)])
theorem t4796_ok : checkTreeNode 12 85 7 [1,0,2,0,4,6,0,0,5,0,3] [] [] t4796 = true := by
  dsimp only [t4796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11722_ok,t11723_ok,t11724_ok,t11725_ok,t11726_ok,t11727_ok]
  decide +kernel
def t4795 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398818c3162882),(1,p 0x172d492e9a2398a18c4122082),(2,p 0x172d492e8a2398a18c4122082),(3,p 0xb96a49144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t4795_ok : checkTreeNode 12 85 7 [1,0,2,6,4,0,0,0,5,0,3] [] [] t4795 = true := by
  decide +kernel
def t4794 : CertTree := (.dual 10002 [(182,p 0x2e5a925d34c831478e41862083102),(909,p 0x2e5a925533c731458a41852082902),(182,p 0x2e52924cf3463142108),(182,p 0x1729492279a318a),(3272,p 0xa52889e318c)] [])
theorem t4794_ok : checkTreeNode 12 85 7 [1,6,2,0,4,0,0,0,5,0,3] [] [] t4794 = true := by
  decide +kernel
def t4793 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f1883162882),(1,p 0x5cb524ba688e628d1483122082),(2,p 0x5cb524ba288e628d1083122082),(3,p 0x172d492289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t4793_ok : checkTreeNode 12 85 7 [1,0,2,0,4,0,0,0,5,0,3] [6] [] t4793 = true := by
  decide +kernel
def t4792 : CertTree := (.branch false t11716 [(1,t11717),(3,t11718),(5,t11719),(6,t11720),(8,t11721)])
theorem t4792_ok : checkTreeNode 12 85 7 [1,0,2,0,4,0,0,5,0,6,3] [] [] t4792 = true := by
  dsimp only [t4792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11716_ok,t11717_ok,t11718_ok,t11719_ok,t11720_ok,t11721_ok]
  decide +kernel
def t4791 : CertTree := (.dual 10002 [(106,p 0x2e5a922d482a992628d1883162882),(1064,p 0x2e5a922d482688e628d1483122082),(373,p 0x2e5a922d482688e628b14830e1882),(319,p 0x5a943cd18c50e1882)] [])
theorem t4791_ok : checkTreeNode 12 85 7 [1,0,2,0,4,0,0,5,6,0,3] [] [] t4791 = true := by
  decide +kernel
def t4790 : CertTree := (.branch false t11710 [(1,t11711),(3,t11712),(5,t11713),(8,t11714),(9,t11715)])
theorem t4790_ok : checkTreeNode 12 85 7 [1,0,2,0,4,0,6,5,0,0,3] [] [] t4790 = true := by
  dsimp only [t4790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11710_ok,t11711_ok,t11712_ok,t11713_ok,t11714_ok,t11715_ok]
  decide +kernel
def t4789 : CertTree := (.branch false t11704 [(1,t11705),(3,t11706),(6,t11707),(8,t11708),(9,t11709)])
theorem t4789_ok : checkTreeNode 12 85 7 [1,0,2,0,4,6,0,5,0,0,3] [] [] t4789 = true := by
  dsimp only [t4789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11704_ok,t11705_ok,t11706_ok,t11707_ok,t11708_ok,t11709_ok]
  decide +kernel
def t4788 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398818c3162882),(1,p 0x175cb4a09a2398a18c4122082),(2,p 0x175cb4a08a2398a18c4122082),(3,p 0x2e5a5244f18c50e1882),(1,p 0x16a50f18c60a1082)] [])
theorem t4788_ok : checkTreeNode 12 85 7 [1,0,2,6,4,0,0,5,0,0,3] [] [] t4788 = true := by
  decide +kernel
def t4787 : CertTree := (.dual 8 [(1,p 0x2eb96941344831458a41852082902),(1,p 0x5c94a479a318a)] [])
theorem t4787_ok : checkTreeNode 12 85 7 [1,6,2,0,4,0,0,5,0,0,3] [] [] t4787 = true := by
  decide +kernel
def t4786 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f1883162882),(1,p 0x5d72d282688e628d1483122082),(2,p 0x5d72d282288e628d1083122082),(3,p 0x5cb4a489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t4786_ok : checkTreeNode 12 85 7 [1,0,2,0,4,0,0,5,0,0,3] [6] [] t4786 = true := by
  decide +kernel
def t4785 : CertTree := (.branch false t11698 [(1,t11699),(3,t11700),(5,t11701),(7,t11702),(8,t11703)])
theorem t4785_ok : checkTreeNode 12 85 7 [1,0,2,0,4,0,5,0,0,6,3] [] [] t4785 = true := by
  dsimp only [t4785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11698_ok,t11699_ok,t11700_ok,t11701_ok,t11702_ok,t11703_ok]
  decide +kernel
def t4784 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t4784_ok : checkTreeNode 12 85 7 [1,0,2,0,4,0,5,0,6,0,3] [] [] t4784 = true := by
  decide +kernel
def t4783 : CertTree := (.branch false t11692 [(1,t11693),(3,t11694),(5,t11695),(8,t11696),(9,t11697)])
theorem t4783_ok : checkTreeNode 12 85 7 [1,0,2,0,4,0,5,6,0,0,3] [] [] t4783 = true := by
  dsimp only [t4783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11692_ok,t11693_ok,t11694_ok,t11695_ok,t11696_ok,t11697_ok]
  decide +kernel
def t4782 : CertTree := (.dual 10000 [(588,p 0x2ebae5a0e2d0610828f1c831a2882),(588,p 0xbae890838910830e1882),(589,p 0xbaa890838910830e1882)] [])
theorem t4782_ok : checkTreeNode 12 85 7 [1,0,2,0,4,6,5,0,0,0,3] [] [] t4782 = true := by
  decide +kernel
def t4781 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398818c3162882),(1,p 0x175d7250722398a18c4122082),(2,p 0x175d7210722398a18c4122082),(3,p 0xbae890838f18c50e1882),(1,p 0xb528421018c60a1082)] [])
theorem t4781_ok : checkTreeNode 12 85 7 [1,0,2,6,4,0,5,0,0,0,3] [] [] t4781 = true := by
  decide +kernel
def t4780 : CertTree := (.dual 8 [(1,p 0x2eba64a0e44731458a41852082902),(1,p 0x174c8420318c),(2,p 0x154c8420318c)] [])
theorem t4780_ok : checkTreeNode 12 85 7 [1,6,2,0,4,0,5,0,0,0,3] [] [] t4780 = true := by
  decide +kernel
def t4779 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t4779_ok : checkTreeNode 12 85 7 [1,0,2,0,4,0,5,0,0,0,3] [6] [] t4779 = true := by
  decide +kernel
def t4778 : CertTree := (.conflictDup 4 6 9 11)
theorem t4778_ok : checkTreeNode 12 85 7 [1,0,2,0,4,5,0,0,0,6,3] [] [] t4778 = true := by
  decide +kernel
def t4777 : CertTree := (.branch false t11686 [(1,t11687),(3,t11688),(6,t11689),(7,t11690),(9,t11691)])
theorem t4777_ok : checkTreeNode 12 85 7 [1,0,2,0,4,5,0,0,6,0,3] [] [] t4777 = true := by
  dsimp only [t4777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11686_ok,t11687_ok,t11688_ok,t11689_ok,t11690_ok,t11691_ok]
  decide +kernel
def t4776 : CertTree := (.branch false t11680 [(1,t11681),(3,t11682),(6,t11683),(8,t11684),(9,t11685)])
theorem t4776_ok : checkTreeNode 12 85 7 [1,0,2,0,4,5,0,6,0,0,3] [] [] t4776 = true := by
  dsimp only [t4776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11680_ok,t11681_ok,t11682_ok,t11683_ok,t11684_ok,t11685_ok]
  decide +kernel
def t4775 : CertTree := (.dual 10000 [(588,p 0x2ebae5a0e2d0610828f1c831a2882),(588,p 0xbae890838910830e1882),(589,p 0xbaa890838910830e1882)] [])
theorem t4775_ok : checkTreeNode 12 85 7 [1,0,2,0,4,5,6,0,0,0,3] [] [] t4775 = true := by
  decide +kernel
def t4774 : CertTree := (.dual 48 [(2,p 0x175d75c939841ca1ce4162882),(1,p 0xbaeba641cc1ce5122082),(2,p 0xbaeba241cc1ce5122082),(3,p 0x5d74511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t4774_ok : checkTreeNode 12 85 7 [1,0,2,6,4,5,0,0,0,0,3] [] [] t4774 = true := by
  decide +kernel
def t4773 : CertTree := (.conflictDup 0 3 4 6)
theorem t4773_ok : checkTreeNode 12 85 7 [1,6,2,0,4,5,0,0,0,0,3] [] [] t4773 = true := by
  decide +kernel
def t4772 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f1883162882),(1,p 0x5d75d320e60e728d1483122082),(2,p 0x5d75d120e60e728d1083122082),(3,p 0xbae8a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t4772_ok : checkTreeNode 12 85 7 [1,0,2,0,4,5,0,0,0,0,3] [6] [] t4772 = true := by
  decide +kernel
def t1693 : CertTree := (.branch false t4800 [(1,t4801),(3,t4802),(5,t4803),(6,t4804),(7,t4805),(8,t4806)])
theorem t1693_ok : checkTreeNode 12 85 6 [1,0,2,0,4,0,0,0,0,5,3] [] [] t1693 = true := by
  dsimp only [t1693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4800_ok,t4801_ok,t4802_ok,t4803_ok,t4804_ok,t4805_ok,t4806_ok]
  decide +kernel
def t1692 : CertTree := (.branch false t4793 [(1,t4794),(3,t4795),(5,t4796),(6,t4797),(7,t4798),(9,t4799)])
theorem t1692_ok : checkTreeNode 12 85 6 [1,0,2,0,4,0,0,0,5,0,3] [] [] t1692 = true := by
  dsimp only [t1692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4793_ok,t4794_ok,t4795_ok,t4796_ok,t4797_ok,t4798_ok,t4799_ok]
  decide +kernel
def t1691 : CertTree := (.branch false t4786 [(1,t4787),(3,t4788),(5,t4789),(6,t4790),(8,t4791),(9,t4792)])
theorem t1691_ok : checkTreeNode 12 85 6 [1,0,2,0,4,0,0,5,0,0,3] [] [] t1691 = true := by
  dsimp only [t1691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4786_ok,t4787_ok,t4788_ok,t4789_ok,t4790_ok,t4791_ok,t4792_ok]
  decide +kernel
def t1690 : CertTree := (.branch false t4779 [(1,t4780),(3,t4781),(5,t4782),(7,t4783),(8,t4784),(9,t4785)])
theorem t1690_ok : checkTreeNode 12 85 6 [1,0,2,0,4,0,5,0,0,0,3] [] [] t1690 = true := by
  dsimp only [t1690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4779_ok,t4780_ok,t4781_ok,t4782_ok,t4783_ok,t4784_ok,t4785_ok]
  decide +kernel
def t1689 : CertTree := (.branch false t4772 [(1,t4773),(3,t4774),(6,t4775),(7,t4776),(8,t4777),(9,t4778)])
theorem t1689_ok : checkTreeNode 12 85 6 [1,0,2,0,4,5,0,0,0,0,3] [] [] t1689 = true := by
  dsimp only [t1689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4772_ok,t4773_ok,t4774_ok,t4775_ok,t4776_ok,t4777_ok,t4778_ok]
  decide +kernel
def t1688 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398818c3162882),(1,p 0x2ebae9a2398a18c4122082),(2,p 0x2ebae8a2398a18c4122082),(3,p 0x175d144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t1688_ok : checkTreeNode 12 85 6 [1,0,2,5,4,0,0,0,0,0,3] [] [] t1688 = true := by
  decide +kernel
def t1687 : CertTree := (.dual 9999 [(1034,p 0x5d755344731458a41852082902),(345,p 0x5d34d13463142108),(1380,p 0x5d344f3463142108),(689,p 0xba689e318c),(690,p 0x2689e318c),(345,p 0x94a439ce)] [])
theorem t1687_ok : checkTreeNode 12 85 6 [1,5,2,0,4,0,0,0,0,0,3] [] [] t1687 = true := by
  decide +kernel
def t1686 : CertTree := (.dual 48 [(2,p 0xbaebae990628f1883162882),(1,p 0xbaeba688e628d1483122082),(2,p 0xbaeba288e628d1083122082),(3,p 0x2eba289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t1686_ok : checkTreeNode 12 85 6 [1,0,2,0,4,0,0,0,0,0,3] [5] [] t1686 = true := by
  decide +kernel
def t438 : CertTree := (.branch false t1686 [(1,t1687),(3,t1688),(5,t1689),(6,t1690),(7,t1691),(8,t1692),(9,t1693)])
theorem t438_ok : checkTreeNode 12 85 5 [1,0,2,0,4,0,0,0,0,0,3] [] [] t438 = true := by
  dsimp only [t438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1686_ok,t1687_ok,t1688_ok,t1689_ok,t1690_ok,t1691_ok,t1692_ok,t1693_ok]
  decide +kernel
end Pure12L85
