import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205699 : CertTree := (.conflictDup 0 3 6 8)
theorem t205699_ok : checkTreeNode 12 85 15 [1,12,4,6,0,5,3,14,11,7,2] [] [] t205699 = true := by
  decide +kernel
def t205698 : CertTree := (.conflictDup 3 5 8 11)
theorem t205698_ok : checkTreeNode 12 85 15 [1,12,4,6,14,5,3,0,11,7,2] [] [] t205698 = true := by
  decide +kernel
def t205697 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t205697_ok : checkTreeNode 12 85 15 [1,12,4,6,0,5,3,0,11,7,2] [14] [] t205697 = true := by
  decide +kernel
def t195664 : CertTree := (.branch false t205697 [(4,t205698),(7,t205699)])
theorem t195664_ok : checkTreeNode 12 85 14 [1,12,4,6,0,5,3,0,11,7,2] [] [] t195664 = true := by
  dsimp only [t195664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205697_ok,t205698_ok,t205699_ok]
  decide +kernel
def t195663 : CertTree := (.conflictDup 0 4 8 11)
theorem t195663_ok : checkTreeNode 12 85 14 [1,11,4,6,0,5,3,0,13,7,2] [] [] t195663 = true := by
  decide +kernel
def t195662 : CertTree := (.conflictDup 0 3 6 8)
theorem t195662_ok : checkTreeNode 12 85 14 [1,11,4,6,0,5,3,13,0,7,2] [] [] t195662 = true := by
  decide +kernel
def t195661 : CertTree := (.conflictDup 1 4 4 7)
theorem t195661_ok : checkTreeNode 12 85 14 [1,11,4,6,13,5,3,0,0,7,2] [] [] t195661 = true := by
  decide +kernel
def t195660 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t195660_ok : checkTreeNode 12 85 14 [1,11,4,6,0,5,3,0,0,7,2] [13] [] t195660 = true := by
  decide +kernel
def t175052 : CertTree := (.dual 13 [(1,p 0x44831468a41852082902),(1,p 0x1120c5162906)] [])
theorem t175052_ok : checkTreeNode 12 85 13 [1,10,4,0,6,0,3,5,12,7,2] [] [] t175052 = true := by
  decide +kernel
def t175051 : CertTree := (.conflictDup 0 3 5 7)
theorem t175051_ok : checkTreeNode 12 85 13 [1,10,4,0,6,12,3,5,0,7,2] [] [] t175051 = true := by
  decide +kernel
def t175050 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x5cb4a04a4e4483143988)] [])
theorem t175050_ok : checkTreeNode 12 85 13 [1,10,4,12,6,0,3,5,0,7,2] [] [] t175050 = true := by
  decide +kernel
def t175049 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t175049_ok : checkTreeNode 12 85 13 [1,10,4,0,6,0,3,5,0,7,2] [12] [] t175049 = true := by
  decide +kernel
def t175048 : CertTree := (.conflictDup 5 8 8 11)
theorem t175048_ok : checkTreeNode 12 85 13 [1,0,4,6,0,5,3,12,11,7,2] [] [] t175048 = true := by
  decide +kernel
def t175047 : CertTree := (.conflictDup 4 7 8 11)
theorem t175047_ok : checkTreeNode 12 85 13 [1,0,4,6,12,5,3,0,11,7,2] [] [] t175047 = true := by
  decide +kernel
def t175046 : CertTree := (.advance 0 2 t195664)
theorem t175046_ok : checkTreeNode 12 85 13 [1,12,4,6,0,5,3,0,11,7,2] [] [] t175046 = true := by
  dsimp only [t175046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195664_ok]
  decide +kernel
def t175045 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t175045_ok : checkTreeNode 12 85 13 [1,0,4,6,0,5,3,0,11,7,2] [12] [] t175045 = true := by
  decide +kernel
def t175044 : CertTree := (.branch false t195660 [(4,t195661),(7,t195662),(8,t195663)])
theorem t175044_ok : checkTreeNode 12 85 13 [1,11,4,6,0,5,3,0,0,7,2] [] [] t175044 = true := by
  dsimp only [t175044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195660_ok,t195661_ok,t195662_ok,t195663_ok]
  decide +kernel
def t175043 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t175043_ok : checkTreeNode 12 85 13 [1,0,4,5,0,11,3,7,12,6,2] [] [] t175043 = true := by
  decide +kernel
def t175042 : CertTree := (.conflictDup 2 5 5 8)
theorem t175042_ok : checkTreeNode 12 85 13 [1,0,4,5,12,11,3,7,0,6,2] [] [] t175042 = true := by
  decide +kernel
def t175041 : CertTree := (.conflictDup 1 4 5 8)
theorem t175041_ok : checkTreeNode 12 85 13 [1,12,4,5,0,11,3,7,0,6,2] [] [] t175041 = true := by
  decide +kernel
def t175040 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t175040_ok : checkTreeNode 12 85 13 [1,0,4,5,0,11,3,7,0,6,2] [12] [] t175040 = true := by
  decide +kernel
def t175039 : CertTree := (.dual 9 [(1,p 0x1e39481ca3122082)] [])
theorem t175039_ok : checkTreeNode 12 85 13 [1,0,4,5,0,7,3,12,11,6,2] [] [] t175039 = true := by
  decide +kernel
def t175038 : CertTree := (.conflictDup 4 6 8 11)
theorem t175038_ok : checkTreeNode 12 85 13 [1,0,4,5,12,7,3,0,11,6,2] [] [] t175038 = true := by
  decide +kernel
def t175037 : CertTree := (.conflictDup 0 3 8 10)
theorem t175037_ok : checkTreeNode 12 85 13 [1,12,4,5,0,7,3,0,11,6,2] [] [] t175037 = true := by
  decide +kernel
def t175036 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t175036_ok : checkTreeNode 12 85 13 [1,0,4,5,0,7,3,0,11,6,2] [12] [] t175036 = true := by
  decide +kernel
def t175035 : CertTree := (.dual 9 [(1,p 0x1e39481ca3122082)] [])
theorem t175035_ok : checkTreeNode 12 85 13 [1,0,4,5,0,7,3,11,12,6,2] [] [] t175035 = true := by
  decide +kernel
def t175034 : CertTree := (.conflictDup 2 5 5 8)
theorem t175034_ok : checkTreeNode 12 85 13 [1,0,4,5,12,7,3,11,0,6,2] [] [] t175034 = true := by
  decide +kernel
def t175033 : CertTree := (.conflictDup 1 4 5 8)
theorem t175033_ok : checkTreeNode 12 85 13 [1,12,4,5,0,7,3,11,0,6,2] [] [] t175033 = true := by
  decide +kernel
def t175032 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t175032_ok : checkTreeNode 12 85 13 [1,0,4,5,0,7,3,11,0,6,2] [12] [] t175032 = true := by
  decide +kernel
def t141328 : CertTree := (.branch false t175049 [(3,t175050),(5,t175051),(8,t175052)])
theorem t141328_ok : checkTreeNode 12 85 12 [1,10,4,0,6,0,3,5,0,7,2] [] [] t141328 = true := by
  dsimp only [t141328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175049_ok,t175050_ok,t175051_ok,t175052_ok]
  decide +kernel
def t141327 : CertTree := (.conflictDup 2 4 6 8)
theorem t141327_ok : checkTreeNode 12 85 12 [1,0,4,10,0,5,3,11,6,7,2] [] [] t141327 = true := by
  decide +kernel
def t141326 : CertTree := (.dual 10000 [(547,p 0x5cb41c4a0c2105162882),(117,p 0x5cb41c420c2105162882),(78,p 0x2e5a0e2106122082),(1055,p 0x1121070e1882)] [])
theorem t141326_ok : checkTreeNode 12 85 12 [1,0,4,10,11,5,3,0,6,7,2] [] [] t141326 = true := by
  decide +kernel
def t141325 : CertTree := (.conflictDup 1 3 8 11)
theorem t141325_ok : checkTreeNode 12 85 12 [1,11,4,10,0,5,3,0,6,7,2] [] [] t141325 = true := by
  decide +kernel
def t141324 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t141324_ok : checkTreeNode 12 85 12 [1,0,4,10,0,5,3,0,6,7,2] [11] [] t141324 = true := by
  decide +kernel
def t141323 : CertTree := (.branch false t175045 [(1,t175046),(4,t175047),(7,t175048)])
theorem t141323_ok : checkTreeNode 12 85 12 [1,0,4,6,0,5,3,0,11,7,2] [] [] t141323 = true := by
  dsimp only [t141323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175045_ok,t175046_ok,t175047_ok,t175048_ok]
  decide +kernel
def t141322 : CertTree := (.dual 9996 [(526,p 0x5cb4a05a4e2d262241481ca31a3082),(263,p 0x5cb4a04a4e25261e394818a3122082),(1579,p 0x25290a1082)] [])
theorem t141322_ok : checkTreeNode 12 85 12 [1,0,4,6,0,5,3,11,0,7,2] [] [] t141322 = true := by
  decide +kernel
def t141321 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t141321_ok : checkTreeNode 12 85 12 [1,0,4,6,11,5,3,0,0,7,2] [] [] t141321 = true := by
  decide +kernel
def t141320 : CertTree := (.advance 0 2 t175044)
theorem t141320_ok : checkTreeNode 12 85 12 [1,11,4,6,0,5,3,0,0,7,2] [] [] t141320 = true := by
  dsimp only [t141320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175044_ok]
  decide +kernel
def t141319 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t141319_ok : checkTreeNode 12 85 12 [1,0,4,6,0,5,3,0,0,7,2] [11] [] t141319 = true := by
  decide +kernel
def t141318 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t141318_ok : checkTreeNode 12 85 12 [1,0,4,5,0,0,3,7,11,6,2] [] [] t141318 = true := by
  decide +kernel
def t141317 : CertTree := (.branch false t175040 [(1,t175041),(4,t175042),(8,t175043)])
theorem t141317_ok : checkTreeNode 12 85 12 [1,0,4,5,0,11,3,7,0,6,2] [] [] t141317 = true := by
  dsimp only [t141317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175040_ok,t175041_ok,t175042_ok,t175043_ok]
  decide +kernel
def t141316 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398818c3162882)] [])
theorem t141316_ok : checkTreeNode 12 85 12 [1,0,4,5,11,0,3,7,0,6,2] [] [] t141316 = true := by
  decide +kernel
def t141315 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e4d11ca40e51852882942),(1,p 0x1725281293912c52902946),(1,p 0x25291e294a)] [])
theorem t141315_ok : checkTreeNode 12 85 12 [1,11,4,5,0,0,3,7,0,6,2] [] [] t141315 = true := by
  decide +kernel
def t141314 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t141314_ok : checkTreeNode 12 85 12 [1,0,4,5,0,0,3,7,0,6,2] [11] [] t141314 = true := by
  decide +kernel
def t141313 : CertTree := (.branch false t175036 [(1,t175037),(4,t175038),(7,t175039)])
theorem t141313_ok : checkTreeNode 12 85 12 [1,0,4,5,0,7,3,0,11,6,2] [] [] t141313 = true := by
  dsimp only [t141313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175036_ok,t175037_ok,t175038_ok,t175039_ok]
  decide +kernel
def t141312 : CertTree := (.branch false t175032 [(1,t175033),(4,t175034),(8,t175035)])
theorem t141312_ok : checkTreeNode 12 85 12 [1,0,4,5,0,7,3,11,0,6,2] [] [] t141312 = true := by
  dsimp only [t141312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175032_ok,t175033_ok,t175034_ok,t175035_ok]
  decide +kernel
def t141311 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t141311_ok : checkTreeNode 12 85 12 [1,0,4,5,11,7,3,0,0,6,2] [] [] t141311 = true := by
  decide +kernel
def t141310 : CertTree := (.dual 3 [(1,p 0xba2420e21061a2948)] [])
theorem t141310_ok : checkTreeNode 12 85 12 [1,11,4,5,0,7,3,0,0,6,2] [] [] t141310 = true := by
  decide +kernel
def t141309 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t141309_ok : checkTreeNode 12 85 12 [1,0,4,5,0,7,3,0,0,6,2] [11] [] t141309 = true := by
  decide +kernel
def t102320 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t102320_ok : checkTreeNode 12 85 11 [1,0,4,0,6,0,3,5,10,7,2] [] [] t102320 = true := by
  decide +kernel
def t102319 : CertTree := (.dual 13 [(1,p 0x5cb4a05a4e2d261292911c83162882)] [])
theorem t102319_ok : checkTreeNode 12 85 11 [1,0,4,0,6,10,3,5,0,7,2] [] [] t102319 = true := by
  decide +kernel
def t102318 : CertTree := (.dual 10002 [(818,p 0x5cb4a05a4e44831439881cc3162882),(91,p 0x172d281693911cc5162882),(455,p 0xb92940f18c5122082)] [])
theorem t102318_ok : checkTreeNode 12 85 11 [1,0,4,10,6,0,3,5,0,7,2] [] [] t102318 = true := by
  decide +kernel
def t102317 : CertTree := (.advance 0 2 t141328)
theorem t102317_ok : checkTreeNode 12 85 11 [1,10,4,0,6,0,3,5,0,7,2] [] [] t102317 = true := by
  dsimp only [t102317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141328_ok]
  decide +kernel
def t102316 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t102316_ok : checkTreeNode 12 85 11 [1,0,4,0,6,0,3,5,0,7,2] [10] [] t102316 = true := by
  decide +kernel
def t102315 : CertTree := (.conflictDup 6 8 8 10)
theorem t102315_ok : checkTreeNode 12 85 11 [1,0,4,0,0,5,3,10,6,7,2] [] [] t102315 = true := by
  decide +kernel
def t102314 : CertTree := (.conflictDup 4 6 8 11)
theorem t102314_ok : checkTreeNode 12 85 11 [1,0,4,0,10,5,3,0,6,7,2] [] [] t102314 = true := by
  decide +kernel
def t102313 : CertTree := (.branch false t141324 [(1,t141325),(4,t141326),(7,t141327)])
theorem t102313_ok : checkTreeNode 12 85 11 [1,0,4,10,0,5,3,0,6,7,2] [] [] t102313 = true := by
  dsimp only [t102313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141324_ok,t141325_ok,t141326_ok,t141327_ok]
  decide +kernel
def t102312 : CertTree := (.conflictDup 0 3 8 11)
theorem t102312_ok : checkTreeNode 12 85 11 [1,10,4,0,0,5,3,0,6,7,2] [] [] t102312 = true := by
  decide +kernel
def t102311 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t102311_ok : checkTreeNode 12 85 11 [1,0,4,0,0,5,3,0,6,7,2] [10] [] t102311 = true := by
  decide +kernel
def t102310 : CertTree := (.branch false t141319 [(1,t141320),(4,t141321),(7,t141322),(8,t141323)])
theorem t102310_ok : checkTreeNode 12 85 11 [1,0,4,6,0,5,3,0,0,7,2] [] [] t102310 = true := by
  dsimp only [t102310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141319_ok,t141320_ok,t141321_ok,t141322_ok,t141323_ok]
  decide +kernel
def t102309 : CertTree := (.conflictDup 6 8 8 10)
theorem t102309_ok : checkTreeNode 12 85 11 [1,0,4,0,5,9,3,10,7,6,2] [] [] t102309 = true := by
  decide +kernel
def t102308 : CertTree := (.conflictDup 3 5 8 11)
theorem t102308_ok : checkTreeNode 12 85 11 [1,0,4,10,5,9,3,0,7,6,2] [] [] t102308 = true := by
  decide +kernel
def t102307 : CertTree := (.conflictDup 0 3 8 11)
theorem t102307_ok : checkTreeNode 12 85 11 [1,10,4,0,5,9,3,0,7,6,2] [] [] t102307 = true := by
  decide +kernel
def t102306 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t102306_ok : checkTreeNode 12 85 11 [1,0,4,0,5,9,3,0,7,6,2] [10] [] t102306 = true := by
  decide +kernel
def t102305 : CertTree := (.conflictDup 0 3 9 11)
theorem t102305_ok : checkTreeNode 12 85 11 [1,7,4,0,5,0,3,6,0,10,2] [] [] t102305 = true := by
  decide +kernel
def t102304 : CertTree := (.dual 10000 [(1111,p 0xb96a48b5205a8e4c831468a41852082902),(556,p 0xb528398c)] [])
theorem t102304_ok : checkTreeNode 12 85 11 [1,7,4,0,5,0,3,6,10,0,2] [] [] t102304 = true := by
  decide +kernel
def t102303 : CertTree := (.dual 10002 [(345,p 0xbae5a50292712930949488e41862083102),(1034,p 0x174c94a02908),(1724,p 0x174c94a02108),(1035,p 0x5c94a42108)] [])
theorem t102303_ok : checkTreeNode 12 85 11 [1,7,4,0,5,10,3,6,0,0,2] [] [] t102303 = true := by
  decide +kernel
def t102302 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c99062873103186),(1,p 0x175cb4a04a4e4473143188),(2,p 0xbae5a504473143188),(3,p 0x172d291e318a),(1,p 0xb528318c)] [])
theorem t102302_ok : checkTreeNode 12 85 11 [1,7,4,10,5,0,3,6,0,0,2] [] [] t102302 = true := by
  decide +kernel
def t102301 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t102301_ok : checkTreeNode 12 85 11 [1,7,4,0,5,0,3,6,0,0,2] [10] [] t102301 = true := by
  decide +kernel
def t102300 : CertTree := (.conflictDup 6 8 8 10)
theorem t102300_ok : checkTreeNode 12 85 11 [1,0,4,5,0,0,3,10,7,6,2] [] [] t102300 = true := by
  decide +kernel
def t102299 : CertTree := (.conflictDup 5 7 8 10)
theorem t102299_ok : checkTreeNode 12 85 11 [1,0,4,5,0,10,3,0,7,6,2] [] [] t102299 = true := by
  decide +kernel
def t102298 : CertTree := (.conflictDup 3 5 8 11)
theorem t102298_ok : checkTreeNode 12 85 11 [1,0,4,5,10,0,3,0,7,6,2] [] [] t102298 = true := by
  decide +kernel
def t102297 : CertTree := (.conflictDup 0 3 8 11)
theorem t102297_ok : checkTreeNode 12 85 11 [1,10,4,5,0,0,3,0,7,6,2] [] [] t102297 = true := by
  decide +kernel
def t102296 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t102296_ok : checkTreeNode 12 85 11 [1,0,4,5,0,0,3,0,7,6,2] [10] [] t102296 = true := by
  decide +kernel
def t102295 : CertTree := (.branch false t141314 [(1,t141315),(4,t141316),(5,t141317),(8,t141318)])
theorem t102295_ok : checkTreeNode 12 85 11 [1,0,4,5,0,0,3,7,0,6,2] [] [] t102295 = true := by
  dsimp only [t102295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141314_ok,t141315_ok,t141316_ok,t141317_ok,t141318_ok]
  decide +kernel
def t102294 : CertTree := (.branch false t141309 [(1,t141310),(4,t141311),(7,t141312),(8,t141313)])
theorem t102294_ok : checkTreeNode 12 85 11 [1,0,4,5,0,7,3,0,0,6,2] [] [] t102294 = true := by
  dsimp only [t102294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141309_ok,t141310_ok,t141311_ok,t141312_ok,t141313_ok]
  decide +kernel
def t64282 : CertTree := (.branch false t102316 [(1,t102317),(3,t102318),(5,t102319),(8,t102320)])
theorem t64282_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,3,5,0,7,2] [] [] t64282 = true := by
  dsimp only [t64282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102316_ok,t102317_ok,t102318_ok,t102319_ok,t102320_ok]
  decide +kernel
def t64281 : CertTree := (.branch false t102311 [(1,t102312),(3,t102313),(4,t102314),(7,t102315)])
theorem t64281_ok : checkTreeNode 12 85 10 [1,0,4,0,0,5,3,0,6,7,2] [] [] t64281 = true := by
  dsimp only [t64281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102311_ok,t102312_ok,t102313_ok,t102314_ok,t102315_ok]
  decide +kernel
def t64280 : CertTree := (.conflictDup 2 4 9 11)
theorem t64280_ok : checkTreeNode 12 85 10 [1,0,4,7,0,5,3,0,6,9,2] [] [] t64280 = true := by
  decide +kernel
def t64279 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394818a3162882),(1,p 0x2e5a922d481e314814a3122082),(2,p 0x172d4916a40f18a4122082),(3,p 0xb96a48d14a40e1882),(1,p 0x5a9414a50a1082)] [])
theorem t64279_ok : checkTreeNode 12 85 10 [1,0,4,7,0,5,3,9,6,0,2] [] [] t64279 = true := by
  decide +kernel
def t64278 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c2105162882),(1,p 0x172d492e4a0e2106122082),(2,p 0x172d492e420e2106122082),(3,p 0xb96a49121070e1882),(1,p 0x5a9421080a1082)] [])
theorem t64278_ok : checkTreeNode 12 85 10 [1,0,4,7,9,5,3,0,6,0,2] [] [] t64278 = true := by
  decide +kernel
def t64277 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e2948),(1,p 0xb96a49321071e2948)] [])
theorem t64277_ok : checkTreeNode 12 85 10 [1,9,4,7,0,5,3,0,6,0,2] [] [] t64277 = true := by
  decide +kernel
def t64276 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394818a3162882),(1,p 0x172d492e4a0e21061e314814a3122082),(2,p 0xb96a497210710830f18a4122082),(3,p 0x5cb524890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t64276_ok : checkTreeNode 12 85 10 [1,0,4,7,0,5,3,0,6,0,2] [9] [] t64276 = true := by
  decide +kernel
def t64275 : CertTree := (.advance 2 4 t102310)
theorem t64275_ok : checkTreeNode 12 85 10 [1,0,4,6,0,5,3,0,0,7,2] [] [] t64275 = true := by
  dsimp only [t64275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102310_ok]
  decide +kernel
def t64274 : CertTree := (.dual 9999 [(278,p 0x890628d1483122082),(833,p 0x88e628d1483122082),(278,p 0x88e628b14830e1882),(555,p 0x1e318a14840e1882)] [])
theorem t64274_ok : checkTreeNode 12 85 10 [1,0,4,0,5,0,3,9,7,6,2] [] [] t64274 = true := by
  decide +kernel
def t64273 : CertTree := (.branch false t102306 [(1,t102307),(3,t102308),(7,t102309)])
theorem t64273_ok : checkTreeNode 12 85 10 [1,0,4,0,5,9,3,0,7,6,2] [] [] t64273 = true := by
  dsimp only [t64273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102306_ok,t102307_ok,t102308_ok,t102309_ok]
  decide +kernel
def t64272 : CertTree := (.conflictDup 2 4 8 10)
theorem t64272_ok : checkTreeNode 12 85 10 [1,0,4,9,5,0,3,0,7,6,2] [] [] t64272 = true := by
  decide +kernel
def t64271 : CertTree := (.conflictDup 1 3 8 10)
theorem t64271_ok : checkTreeNode 12 85 10 [1,9,4,0,5,0,3,0,7,6,2] [] [] t64271 = true := by
  decide +kernel
def t64270 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t64270_ok : checkTreeNode 12 85 10 [1,0,4,0,5,0,3,0,7,6,2] [9] [] t64270 = true := by
  decide +kernel
def t64269 : CertTree := (.dual 9999 [(278,p 0x890628d1483122082),(833,p 0x88e628d1483122082),(278,p 0x88e628b14830e1882),(555,p 0x1e318a14840e1882)] [])
theorem t64269_ok : checkTreeNode 12 85 10 [1,0,4,0,5,0,3,7,9,6,2] [] [] t64269 = true := by
  decide +kernel
def t64268 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938d10830e1882),(1731,p 0xa1082)] [])
theorem t64268_ok : checkTreeNode 12 85 10 [1,0,4,0,5,9,3,7,0,6,2] [] [] t64268 = true := by
  decide +kernel
def t64267 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418818c3162882),(527,p 0x2e5a502d2722418a1cc4162882)] [])
theorem t64267_ok : checkTreeNode 12 85 10 [1,0,4,9,5,0,3,7,0,6,2] [] [] t64267 = true := by
  decide +kernel
def t64266 : CertTree := (.conflictDup 0 2 6 8)
theorem t64266_ok : checkTreeNode 12 85 10 [1,9,4,0,5,0,3,7,0,6,2] [] [] t64266 = true := by
  decide +kernel
def t64265 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64265_ok : checkTreeNode 12 85 10 [1,0,4,0,5,0,3,7,0,6,2] [9] [] t64265 = true := by
  decide +kernel
def t64264 : CertTree := (.conflictDup 1 3 9 11)
theorem t64264_ok : checkTreeNode 12 85 10 [1,7,4,0,5,0,3,0,6,9,2] [] [] t64264 = true := by
  decide +kernel
def t64263 : CertTree := (.conflictDup 0 3 6 8)
theorem t64263_ok : checkTreeNode 12 85 10 [1,7,4,0,5,0,3,9,6,0,2] [] [] t64263 = true := by
  decide +kernel
def t64262 : CertTree := (.conflictDup 0 3 5 7)
theorem t64262_ok : checkTreeNode 12 85 10 [1,7,4,0,5,9,3,0,6,0,2] [] [] t64262 = true := by
  decide +kernel
def t64261 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t64261_ok : checkTreeNode 12 85 10 [1,7,4,9,5,0,3,0,6,0,2] [] [] t64261 = true := by
  decide +kernel
def t64260 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t64260_ok : checkTreeNode 12 85 10 [1,7,4,0,5,0,3,0,6,0,2] [9] [] t64260 = true := by
  decide +kernel
def t64259 : CertTree := (.branch false t102301 [(3,t102302),(5,t102303),(8,t102304),(9,t102305)])
theorem t64259_ok : checkTreeNode 12 85 10 [1,7,4,0,5,0,3,6,0,0,2] [] [] t64259 = true := by
  dsimp only [t64259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102301_ok,t102302_ok,t102303_ok,t102304_ok,t102305_ok]
  decide +kernel
def t64258 : CertTree := (.conflictDup 0 3 9 11)
theorem t64258_ok : checkTreeNode 12 85 10 [1,6,4,0,5,0,3,0,8,9,2] [] [] t64258 = true := by
  decide +kernel
def t64257 : CertTree := (.dual 10001 [(147,p 0xb96a48b5205a8e4c931478c41852082902),(882,p 0xb96a48b5205a8e4c831458a41852082902),(442,p 0xb96a4911cc5162106)] [])
theorem t64257_ok : checkTreeNode 12 85 10 [1,6,4,0,5,0,3,9,8,0,2] [] [] t64257 = true := by
  decide +kernel
def t64256 : CertTree := (.dual 10004 [(536,p 0xb96a4972d0712830941478e41862083102),(357,p 0x5a944c841c2108),(2143,p 0x16a5084202108),(357,p 0xb5284210)] [])
theorem t64256_ok : checkTreeNode 12 85 10 [1,6,4,0,5,9,3,0,8,0,2] [] [] t64256 = true := by
  decide +kernel
def t64255 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t64255_ok : checkTreeNode 12 85 10 [1,6,4,9,5,0,3,0,8,0,2] [] [] t64255 = true := by
  decide +kernel
def t64254 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t64254_ok : checkTreeNode 12 85 10 [1,6,4,0,5,0,3,0,8,0,2] [9] [] t64254 = true := by
  decide +kernel
def t64253 : CertTree := (.branch false t102296 [(1,t102297),(4,t102298),(5,t102299),(7,t102300)])
theorem t64253_ok : checkTreeNode 12 85 10 [1,0,4,5,0,0,3,0,7,6,2] [] [] t64253 = true := by
  dsimp only [t64253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102296_ok,t102297_ok,t102298_ok,t102299_ok,t102300_ok]
  decide +kernel
def t64252 : CertTree := (.advance 6 8 t102295)
theorem t64252_ok : checkTreeNode 12 85 10 [1,0,4,5,0,0,3,7,0,6,2] [] [] t64252 = true := by
  dsimp only [t64252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102295_ok]
  decide +kernel
def t64251 : CertTree := (.advance 5 7 t102294)
theorem t64251_ok : checkTreeNode 12 85 10 [1,0,4,5,0,7,3,0,0,6,2] [] [] t64251 = true := by
  dsimp only [t64251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102294_ok]
  decide +kernel
def t34360 : CertTree := (.advance 9 11 t64282)
theorem t34360_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,3,5,0,7,2] [] [] t34360 = true := by
  dsimp only [t34360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64282_ok]
  decide +kernel
def t34359 : CertTree := (.advance 9 11 t64281)
theorem t34359_ok : checkTreeNode 12 85 9 [1,0,4,0,0,5,3,0,6,7,2] [] [] t34359 = true := by
  dsimp only [t34359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64281_ok]
  decide +kernel
def t34358 : CertTree := (.branch false t64276 [(1,t64277),(4,t64278),(7,t64279),(9,t64280)])
theorem t34358_ok : checkTreeNode 12 85 9 [1,0,4,7,0,5,3,0,6,0,2] [] [] t34358 = true := by
  dsimp only [t34358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64276_ok,t64277_ok,t64278_ok,t64279_ok,t64280_ok]
  decide +kernel
def t34357 : CertTree := (.advance 9 11 t64275)
theorem t34357_ok : checkTreeNode 12 85 9 [1,0,4,6,0,5,3,0,0,7,2] [] [] t34357 = true := by
  dsimp only [t34357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64275_ok]
  decide +kernel
def t34356 : CertTree := (.branch false t64270 [(1,t64271),(3,t64272),(5,t64273),(7,t64274)])
theorem t34356_ok : checkTreeNode 12 85 9 [1,0,4,0,5,0,3,0,7,6,2] [] [] t34356 = true := by
  dsimp only [t34356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64270_ok,t64271_ok,t64272_ok,t64273_ok,t64274_ok]
  decide +kernel
def t34355 : CertTree := (.branch false t64265 [(1,t64266),(3,t64267),(5,t64268),(8,t64269)])
theorem t34355_ok : checkTreeNode 12 85 9 [1,0,4,0,5,0,3,7,0,6,2] [] [] t34355 = true := by
  dsimp only [t34355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64265_ok,t64266_ok,t64267_ok,t64268_ok,t64269_ok]
  decide +kernel
def t34354 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t34354_ok : checkTreeNode 12 85 9 [1,0,4,0,5,0,3,8,6,7,2] [] [] t34354 = true := by
  decide +kernel
def t34353 : CertTree := (.conflictDup 4 6 8 10)
theorem t34353_ok : checkTreeNode 12 85 9 [1,0,4,0,5,8,3,0,6,7,2] [] [] t34353 = true := by
  decide +kernel
def t34352 : CertTree := (.conflictDup 3 5 8 10)
theorem t34352_ok : checkTreeNode 12 85 9 [1,0,4,8,5,0,3,0,6,7,2] [] [] t34352 = true := by
  decide +kernel
def t34351 : CertTree := (.conflictDup 0 2 9 11)
theorem t34351_ok : checkTreeNode 12 85 9 [1,8,4,0,5,0,3,0,6,7,2] [] [] t34351 = true := by
  decide +kernel
def t34350 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t34350_ok : checkTreeNode 12 85 9 [1,0,4,0,5,0,3,0,6,7,2] [8] [] t34350 = true := by
  decide +kernel
def t34349 : CertTree := (.branch false t64260 [(3,t64261),(5,t64262),(7,t64263),(9,t64264)])
theorem t34349_ok : checkTreeNode 12 85 9 [1,7,4,0,5,0,3,0,6,0,2] [] [] t34349 = true := by
  dsimp only [t34349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64260_ok,t64261_ok,t64262_ok,t64263_ok,t64264_ok]
  decide +kernel
def t34348 : CertTree := (.advance 6 8 t64259)
theorem t34348_ok : checkTreeNode 12 85 9 [1,7,4,0,5,0,3,6,0,0,2] [] [] t34348 = true := by
  dsimp only [t34348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64259_ok]
  decide +kernel
def t34347 : CertTree := (.conflictDup 1 3 9 11)
theorem t34347_ok : checkTreeNode 12 85 9 [1,6,4,0,5,0,3,0,0,8,2] [] [] t34347 = true := by
  decide +kernel
def t34346 : CertTree := (.branch false t64254 [(3,t64255),(5,t64256),(7,t64257),(9,t64258)])
theorem t34346_ok : checkTreeNode 12 85 9 [1,6,4,0,5,0,3,0,8,0,2] [] [] t34346 = true := by
  dsimp only [t34346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64254_ok,t64255_ok,t64256_ok,t64257_ok,t64258_ok]
  decide +kernel
def t34345 : CertTree := (.conflictDup 0 3 6 8)
theorem t34345_ok : checkTreeNode 12 85 9 [1,6,4,0,5,0,3,8,0,0,2] [] [] t34345 = true := by
  decide +kernel
def t34344 : CertTree := (.conflictDup 0 3 5 7)
theorem t34344_ok : checkTreeNode 12 85 9 [1,6,4,0,5,8,3,0,0,0,2] [] [] t34344 = true := by
  decide +kernel
def t34343 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t34343_ok : checkTreeNode 12 85 9 [1,6,4,8,5,0,3,0,0,0,2] [] [] t34343 = true := by
  decide +kernel
def t34342 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t34342_ok : checkTreeNode 12 85 9 [1,6,4,0,5,0,3,0,0,0,2] [8] [] t34342 = true := by
  decide +kernel
def t34341 : CertTree := (.advance 2 4 t64253)
theorem t34341_ok : checkTreeNode 12 85 9 [1,0,4,5,0,0,3,0,7,6,2] [] [] t34341 = true := by
  dsimp only [t34341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64253_ok]
  decide +kernel
def t34340 : CertTree := (.advance 2 4 t64252)
theorem t34340_ok : checkTreeNode 12 85 9 [1,0,4,5,0,0,3,7,0,6,2] [] [] t34340 = true := by
  dsimp only [t34340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64252_ok]
  decide +kernel
def t34339 : CertTree := (.advance 2 4 t64251)
theorem t34339_ok : checkTreeNode 12 85 9 [1,0,4,5,0,7,3,0,0,6,2] [] [] t34339 = true := by
  dsimp only [t34339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64251_ok]
  decide +kernel
def t17340 : CertTree := (.advance 6 8 t34360)
theorem t17340_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,3,5,0,7,2] [] [] t17340 = true := by
  dsimp only [t17340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34360_ok]
  decide +kernel
def t17339 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t17339_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,3,5,7,0,2] [] [] t17339 = true := by
  decide +kernel
def t17338 : CertTree := (.dual 10002 [(625,p 0x175cb4a05a4e2d2614929120831a3082),(938,p 0x1725290e1882)] [])
theorem t17338_ok : checkTreeNode 12 85 8 [1,0,4,0,6,7,3,5,0,0,2] [] [] t17338 = true := by
  decide +kernel
def t17337 : CertTree := (.dual 9998 [(526,p 0x175cb4a05a4e4c8314398818c3162882),(181,p 0x5d72d2816939320c5162882),(115,p 0x5d72d2816939320c5122082),(181,p 0x5d72d2816939120c5122082),(148,p 0x2e4a5220c60e1882),(148,p 0x5a9420c60e1882),(691,p 0x5a9418c60a1082)] [])
theorem t17337_ok : checkTreeNode 12 85 8 [1,0,4,7,6,0,3,5,0,0,2] [] [] t17337 = true := by
  decide +kernel
def t17336 : CertTree := (.conflictDup 0 2 6 8)
theorem t17336_ok : checkTreeNode 12 85 8 [1,7,4,0,6,0,3,5,0,0,2] [] [] t17336 = true := by
  decide +kernel
def t17335 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t17335_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,3,5,0,0,2] [7] [] t17335 = true := by
  decide +kernel
def t17334 : CertTree := (.advance 5 7 t34359)
theorem t17334_ok : checkTreeNode 12 85 8 [1,0,4,0,0,5,3,0,6,7,2] [] [] t17334 = true := by
  dsimp only [t17334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34359_ok]
  decide +kernel
def t17333 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t17333_ok : checkTreeNode 12 85 8 [1,0,4,0,0,5,3,7,6,0,2] [] [] t17333 = true := by
  decide +kernel
def t17332 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t17332_ok : checkTreeNode 12 85 8 [1,0,4,0,7,5,3,0,6,0,2] [] [] t17332 = true := by
  decide +kernel
def t17331 : CertTree := (.advance 5 7 t34358)
theorem t17331_ok : checkTreeNode 12 85 8 [1,0,4,7,0,5,3,0,6,0,2] [] [] t17331 = true := by
  dsimp only [t17331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34358_ok]
  decide +kernel
def t17330 : CertTree := (.conflictDup 0 2 5 7)
theorem t17330_ok : checkTreeNode 12 85 8 [1,7,4,0,0,5,3,0,6,0,2] [] [] t17330 = true := by
  decide +kernel
def t17329 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t17329_ok : checkTreeNode 12 85 8 [1,0,4,0,0,5,3,0,6,0,2] [7] [] t17329 = true := by
  decide +kernel
def t17328 : CertTree := (.advance 5 7 t34357)
theorem t17328_ok : checkTreeNode 12 85 8 [1,0,4,6,0,5,3,0,0,7,2] [] [] t17328 = true := by
  dsimp only [t17328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34357_ok]
  decide +kernel
def t17327 : CertTree := (.dual 8 [(1,p 0x172d492e4a0e25061e394818a3122082),(1,p 0x2d4a0a1082)] [])
theorem t17327_ok : checkTreeNode 12 85 8 [1,0,4,6,0,5,3,0,7,0,2] [] [] t17327 = true := by
  decide +kernel
def t17326 : CertTree := (.conflictDup 2 4 6 8)
theorem t17326_ok : checkTreeNode 12 85 8 [1,0,4,6,0,5,3,7,0,0,2] [] [] t17326 = true := by
  decide +kernel
def t17325 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c2105162882),(1,p 0x2ebae4a0e2106122082),(2,p 0x2ebae420e2106122082),(3,p 0x175d121070e1882),(1,p 0x5a9421080a1082)] [])
theorem t17325_ok : checkTreeNode 12 85 8 [1,0,4,6,7,5,3,0,0,0,2] [] [] t17325 = true := by
  decide +kernel
def t17324 : CertTree := (.conflictDup 0 2 5 7)
theorem t17324_ok : checkTreeNode 12 85 8 [1,7,4,6,0,5,3,0,0,0,2] [] [] t17324 = true := by
  decide +kernel
def t17323 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394818a3162882),(1,p 0x2ebae4a0e21061e314814a3122082),(2,p 0x175d7210710830f18a4122082),(3,p 0xbae890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t17323_ok : checkTreeNode 12 85 8 [1,0,4,6,0,5,3,0,0,0,2] [7] [] t17323 = true := by
  decide +kernel
def t17322 : CertTree := (.advance 9 11 t34356)
theorem t17322_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,3,0,7,6,2] [] [] t17322 = true := by
  dsimp only [t17322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34356_ok]
  decide +kernel
def t17321 : CertTree := (.advance 9 11 t34355)
theorem t17321_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,3,7,0,6,2] [] [] t17321 = true := by
  dsimp only [t17321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34355_ok]
  decide +kernel
def t17320 : CertTree := (.dual 10000 [(245,p 0xbae5a0e2d0616829120831e3882),(147,p 0xbae5a0e2d0612828f1c83162882),(588,p 0x5d1210710830b10830e1882),(295,p 0x2e890838b10830e1882),(588,p 0x2e890838910830e1882)] [])
theorem t17320_ok : checkTreeNode 12 85 8 [1,0,4,0,5,7,3,0,0,6,2] [] [] t17320 = true := by
  decide +kernel
def t17319 : CertTree := (.dual 10001 [(156,p 0xbae5a0e44831439881cc3162882),(313,p 0xbae5a0e44731439881cc3162882),(312,p 0xbae520e447314398818c3162882),(157,p 0xbae520e447314318818c3162882),(156,p 0xbae4a0e447314318818c3162882),(156,p 0xbae420e3c7314318818c3162882)] [])
theorem t17319_ok : checkTreeNode 12 85 8 [1,0,4,7,5,0,3,0,0,6,2] [] [] t17319 = true := by
  decide +kernel
def t17318 : CertTree := (.conflictDup 0 2 9 11)
theorem t17318_ok : checkTreeNode 12 85 8 [1,7,4,0,5,0,3,0,0,6,2] [] [] t17318 = true := by
  decide +kernel
def t17317 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t17317_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,3,0,0,6,2] [7] [] t17317 = true := by
  decide +kernel
def t17316 : CertTree := (.branch false t34350 [(1,t34351),(3,t34352),(5,t34353),(7,t34354)])
theorem t17316_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,3,0,6,7,2] [] [] t17316 = true := by
  dsimp only [t17316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34350_ok,t34351_ok,t34352_ok,t34353_ok,t34354_ok]
  decide +kernel
def t17315 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t17315_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,3,7,6,0,2] [] [] t17315 = true := by
  decide +kernel
def t17314 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t17314_ok : checkTreeNode 12 85 8 [1,0,4,0,5,7,3,0,6,0,2] [] [] t17314 = true := by
  decide +kernel
def t17313 : CertTree := (.dual 10002 [(667,p 0x172d492e5a0e4c8314398818c3162882),(83,p 0x5cb524b96838f1cc5162882),(1000,p 0x5cb524890838f18c50e1882)] [])
theorem t17313_ok : checkTreeNode 12 85 8 [1,0,4,7,5,0,3,0,6,0,2] [] [] t17313 = true := by
  decide +kernel
def t17312 : CertTree := (.advance 0 2 t34349)
theorem t17312_ok : checkTreeNode 12 85 8 [1,7,4,0,5,0,3,0,6,0,2] [] [] t17312 = true := by
  dsimp only [t17312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34349_ok]
  decide +kernel
def t17311 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f1883162882),(1,p 0x2e5a925c941c88e628d1483122082),(2,p 0x2e5a925c841c88e628d1083122082),(3,p 0xb96a49121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t17311_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,3,0,6,0,2] [7] [] t17311 = true := by
  decide +kernel
def t17310 : CertTree := (.conflictDup 6 8 9 11)
theorem t17310_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,3,6,0,7,2] [] [] t17310 = true := by
  decide +kernel
def t17309 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t17309_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,3,6,7,0,2] [] [] t17309 = true := by
  decide +kernel
def t17308 : CertTree := (.dual 10002 [(625,p 0x175cb4a05a4e2d2614929120831a3082),(938,p 0x1725290e1882)] [])
theorem t17308_ok : checkTreeNode 12 85 8 [1,0,4,0,5,7,3,6,0,0,2] [] [] t17308 = true := by
  decide +kernel
def t17307 : CertTree := (.dual 10002 [(531,p 0x175cb4a05a4e4c8314398818c3162882),(439,p 0x175cb4a04a4e447314398818c3162882),(151,p 0x5d729281a318a18c40a1082),(19,p 0x5d725281a318a18c40a1082),(15,p 0x5d525281a318a18c40a1082),(19,p 0x1729291a318a18c40a1082),(351,p 0x2e525218c60a1082),(215,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t17307_ok : checkTreeNode 12 85 8 [1,0,4,7,5,0,3,6,0,0,2] [] [] t17307 = true := by
  decide +kernel
def t17306 : CertTree := (.advance 0 2 t34348)
theorem t17306_ok : checkTreeNode 12 85 8 [1,7,4,0,5,0,3,6,0,0,2] [] [] t17306 = true := by
  dsimp only [t17306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34348_ok]
  decide +kernel
def t17305 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t17305_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,3,6,0,0,2] [7] [] t17305 = true := by
  decide +kernel
def t17304 : CertTree := (.branch false t34342 [(3,t34343),(5,t34344),(7,t34345),(8,t34346),(9,t34347)])
theorem t17304_ok : checkTreeNode 12 85 8 [1,6,4,0,5,0,3,0,0,0,2] [] [] t17304 = true := by
  dsimp only [t17304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34342_ok,t34343_ok,t34344_ok,t34345_ok,t34346_ok,t34347_ok]
  decide +kernel
def t17303 : CertTree := (.advance 9 11 t34341)
theorem t17303_ok : checkTreeNode 12 85 8 [1,0,4,5,0,0,3,0,7,6,2] [] [] t17303 = true := by
  dsimp only [t17303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34341_ok]
  decide +kernel
def t17302 : CertTree := (.advance 9 11 t34340)
theorem t17302_ok : checkTreeNode 12 85 8 [1,0,4,5,0,0,3,7,0,6,2] [] [] t17302 = true := by
  dsimp only [t17302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34340_ok]
  decide +kernel
def t17301 : CertTree := (.advance 9 11 t34339)
theorem t17301_ok : checkTreeNode 12 85 8 [1,0,4,5,0,7,3,0,0,6,2] [] [] t17301 = true := by
  dsimp only [t17301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34339_ok]
  decide +kernel
def t17300 : CertTree := (.dual 10001 [(156,p 0xbae5a0e44831439881cc3162882),(313,p 0xbae5a0e44731439881cc3162882),(312,p 0xbae520e447314398818c3162882),(157,p 0xbae520e447314318818c3162882),(156,p 0xbae4a0e447314318818c3162882),(156,p 0xbae420e3c7314318818c3162882)] [])
theorem t17300_ok : checkTreeNode 12 85 8 [1,0,4,5,7,0,3,0,0,6,2] [] [] t17300 = true := by
  decide +kernel
def t17299 : CertTree := (.conflictDup 0 2 9 11)
theorem t17299_ok : checkTreeNode 12 85 8 [1,7,4,5,0,0,3,0,0,6,2] [] [] t17299 = true := by
  decide +kernel
def t17298 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t17298_ok : checkTreeNode 12 85 8 [1,0,4,5,0,0,3,0,0,6,2] [7] [] t17298 = true := by
  decide +kernel
def t8071 : CertTree := (.conflictDup 6 8 9 11)
theorem t8071_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,3,5,0,6,2] [] [] t8071 = true := by
  decide +kernel
def t8070 : CertTree := (.dual 9998 [(526,p 0x2e5a922d4816a39344f1883162882),(181,p 0x2e5a922d4816a39344b1483162882),(115,p 0x2e5a922d4816a39344b1483122082),(181,p 0x2e5a922d4816a39144b1483122082),(148,p 0x16a5112c910830e1882),(148,p 0x5a9444b10840e1882),(543,p 0x5a9434b10840a1082),(148,p 0x16a50d14a50a1082)] [])
theorem t8070_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,3,5,6,0,2] [] [] t8070 = true := by
  decide +kernel
def t8069 : CertTree := (.dual 10000 [(273,p 0x2eb96940b49c5a4c4512083162882),(454,p 0x2eb96940b49c5a4c44d1883122082),(1273,p 0x2e4a5234910830e1882)] [])
theorem t8069_ok : checkTreeNode 12 85 7 [1,0,4,0,0,6,3,5,0,0,2] [] [] t8069 = true := by
  decide +kernel
def t8068 : CertTree := (.branch false t17335 [(1,t17336),(3,t17337),(5,t17338),(8,t17339),(9,t17340)])
theorem t8068_ok : checkTreeNode 12 85 7 [1,0,4,0,6,0,3,5,0,0,2] [] [] t8068 = true := by
  dsimp only [t8068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17335_ok,t17336_ok,t17337_ok,t17338_ok,t17339_ok,t17340_ok]
  decide +kernel
def t8067 : CertTree := (.dual 10002 [(676,p 0x2eb96940b49c9a2394818a3162882),(135,p 0x2eb96940b49c9a2394818a3122082),(270,p 0x2eb92940949c896294814a3122082),(541,p 0xb92948f14a50e1882)] [])
theorem t8067_ok : checkTreeNode 12 85 7 [1,0,4,6,0,0,3,5,0,0,2] [] [] t8067 = true := by
  decide +kernel
def t8066 : CertTree := (.dual 10000 [(227,p 0x2eb96940b49c9a278c41852082902),(682,p 0x2eb96940b49c9a268a41852082902),(909,p 0x5c94a47962108),(455,p 0xb5286962108)] [])
theorem t8066_ok : checkTreeNode 12 85 7 [1,6,4,0,0,0,3,5,0,0,2] [] [] t8066 = true := by
  decide +kernel
def t8065 : CertTree := (.dual 48 [(2,p 0x5d72d2816939344f1883162882),(1,p 0x5d72d281293913cd1483122082),(2,p 0x2eb9694113cd1083122082),(3,p 0x2e5a523cd14840e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t8065_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,3,5,0,0,2] [6] [] t8065 = true := by
  decide +kernel
def t8064 : CertTree := (.conflictDup 5 7 9 11)
theorem t8064_ok : checkTreeNode 12 85 7 [1,0,4,0,0,5,3,0,0,6,2] [] [] t8064 = true := by
  decide +kernel
def t8063 : CertTree := (.branch false t17329 [(1,t17330),(3,t17331),(4,t17332),(7,t17333),(9,t17334)])
theorem t8063_ok : checkTreeNode 12 85 7 [1,0,4,0,0,5,3,0,6,0,2] [] [] t8063 = true := by
  dsimp only [t8063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17329_ok,t17330_ok,t17331_ok,t17332_ok,t17333_ok,t17334_ok]
  decide +kernel
def t8062 : CertTree := (.dual 10000 [(273,p 0x2eb96940b49c5a4c4512083162882),(454,p 0x2eb96940b49c5a4c44d1883122082),(1273,p 0x2e4a5234910830e1882)] [])
theorem t8062_ok : checkTreeNode 12 85 7 [1,0,4,0,0,5,3,6,0,0,2] [] [] t8062 = true := by
  decide +kernel
def t8061 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d0616829120831e3882),(1250,p 0x2eba2420e14840e1882)] [])
theorem t8061_ok : checkTreeNode 12 85 7 [1,0,4,0,6,5,3,0,0,0,2] [] [] t8061 = true := by
  decide +kernel
def t8060 : CertTree := (.branch false t17323 [(1,t17324),(4,t17325),(7,t17326),(8,t17327),(9,t17328)])
theorem t8060_ok : checkTreeNode 12 85 7 [1,0,4,6,0,5,3,0,0,0,2] [] [] t8060 = true := by
  dsimp only [t8060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17323_ok,t17324_ok,t17325_ok,t17326_ok,t17327_ok,t17328_ok]
  decide +kernel
def t8059 : CertTree := (.dual 10001 [(1667,p 0x2eba64a0e21061e58841842082102),(1666,p 0x5d321081a2108)] [])
theorem t8059_ok : checkTreeNode 12 85 7 [1,6,4,0,0,5,3,0,0,0,2] [] [] t8059 = true := by
  decide +kernel
def t8058 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f1883162882),(1,p 0x5d75c941c420c3cd1483122082),(2,p 0x5d75c841c420c3cd1083122082),(3,p 0xbae890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t8058_ok : checkTreeNode 12 85 7 [1,0,4,0,0,5,3,0,0,0,2] [6] [] t8058 = true := by
  decide +kernel
def t8057 : CertTree := (.branch false t17317 [(1,t17318),(3,t17319),(5,t17320),(7,t17321),(8,t17322)])
theorem t8057_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,3,0,0,6,2] [] [] t8057 = true := by
  dsimp only [t8057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17317_ok,t17318_ok,t17319_ok,t17320_ok,t17321_ok,t17322_ok]
  decide +kernel
def t8056 : CertTree := (.branch false t17311 [(1,t17312),(3,t17313),(5,t17314),(7,t17315),(9,t17316)])
theorem t8056_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,3,0,6,0,2] [] [] t8056 = true := by
  dsimp only [t8056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17311_ok,t17312_ok,t17313_ok,t17314_ok,t17315_ok,t17316_ok]
  decide +kernel
def t8055 : CertTree := (.branch false t17305 [(1,t17306),(3,t17307),(5,t17308),(8,t17309),(9,t17310)])
theorem t8055_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,3,6,0,0,2] [] [] t8055 = true := by
  dsimp only [t8055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17305_ok,t17306_ok,t17307_ok,t17308_ok,t17309_ok,t17310_ok]
  decide +kernel
def t8054 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d0616829120831e3882),(1250,p 0x2eba2420e14840e1882)] [])
theorem t8054_ok : checkTreeNode 12 85 7 [1,0,4,0,5,6,3,0,0,0,2] [] [] t8054 = true := by
  decide +kernel
def t8053 : CertTree := (.dual 10000 [(117,p 0x2ebae5a0e4c831439881cc3162882),(430,p 0x2ebae5a0e4c8314398818c3162882),(117,p 0x2ebae5a0e448314398818c3162882),(78,p 0xbaeb9683911cc5122082),(860,p 0xbae890838f18c50e1882),(195,p 0x2e9a2420e1cc60e1882),(234,p 0x5294)] [])
theorem t8053_ok : checkTreeNode 12 85 7 [1,0,4,6,5,0,3,0,0,0,2] [] [] t8053 = true := by
  decide +kernel
def t8052 : CertTree := (.advance 0 2 t17304)
theorem t8052_ok : checkTreeNode 12 85 7 [1,6,4,0,5,0,3,0,0,0,2] [] [] t8052 = true := by
  dsimp only [t8052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17304_ok]
  decide +kernel
def t8051 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t8051_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,3,0,0,0,2] [6] [] t8051 = true := by
  decide +kernel
def t8050 : CertTree := (.branch false t17298 [(1,t17299),(4,t17300),(5,t17301),(7,t17302),(8,t17303)])
theorem t8050_ok : checkTreeNode 12 85 7 [1,0,4,5,0,0,3,0,0,6,2] [] [] t8050 = true := by
  dsimp only [t8050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17298_ok,t17299_ok,t17300_ok,t17301_ok,t17302_ok,t17303_ok]
  decide +kernel
def t8049 : CertTree := (.dual 10002 [(690,p 0x2e5a925cb41c99e39481ca3162882),(172,p 0x2e5a925cb41c99e394818a3122082),(345,p 0x172d4926420e3cb14a4122082),(345,p 0x172d4910840f14a50e1882),(172,p 0xb528318c)] [])
theorem t8049_ok : checkTreeNode 12 85 7 [1,0,4,5,0,0,3,0,6,0,2] [] [] t8049 = true := by
  decide +kernel
def t8048 : CertTree := (.conflictDup 2 4 6 8)
theorem t8048_ok : checkTreeNode 12 85 7 [1,0,4,5,0,0,3,6,0,0,2] [] [] t8048 = true := by
  decide +kernel
def t8047 : CertTree := (.conflictDup 2 4 5 7)
theorem t8047_ok : checkTreeNode 12 85 7 [1,0,4,5,0,6,3,0,0,0,2] [] [] t8047 = true := by
  decide +kernel
def t8046 : CertTree := (.dual 10000 [(117,p 0x2ebae5a0e4c831439881cc3162882),(430,p 0x2ebae5a0e4c8314398818c3162882),(117,p 0x2ebae5a0e448314398818c3162882),(78,p 0xbaeb9683911cc5122082),(860,p 0xbae890838f18c50e1882),(195,p 0x2e9a2420e1cc60e1882),(234,p 0x5294)] [])
theorem t8046_ok : checkTreeNode 12 85 7 [1,0,4,5,6,0,3,0,0,0,2] [] [] t8046 = true := by
  decide +kernel
def t8045 : CertTree := (.dual 10002 [(55,p 0x2ebae5a0e4d11ca40c51862883142),(164,p 0x2ebae5a0e4d11ca40c51852882942),(54,p 0x2ebae4a0e45118a40c51852882942),(765,p 0xbaeb9283913c62902946),(55,p 0xbaea9083913c62902946),(492,p 0x5d744841c79a2948),(328,p 0x5d321081e294a),(218,p 0x5a9421081a294a)] [])
theorem t8045_ok : checkTreeNode 12 85 7 [1,6,4,5,0,0,3,0,0,0,2] [] [] t8045 = true := by
  decide +kernel
def t8044 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394818a3162882),(1,p 0x5d75c941c89e314814a3122082),(2,p 0x2ebae420e44f18a4122082),(3,p 0x2eba2420e3cd14a40e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t8044_ok : checkTreeNode 12 85 7 [1,0,4,5,0,0,3,0,0,0,2] [6] [] t8044 = true := by
  decide +kernel
def t3073 : CertTree := (.branch false t8065 [(1,t8066),(3,t8067),(4,t8068),(5,t8069),(8,t8070),(9,t8071)])
theorem t3073_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,3,5,0,0,2] [] [] t3073 = true := by
  dsimp only [t3073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8065_ok,t8066_ok,t8067_ok,t8068_ok,t8069_ok,t8070_ok,t8071_ok]
  decide +kernel
def t3072 : CertTree := (.branch false t8058 [(1,t8059),(3,t8060),(4,t8061),(7,t8062),(8,t8063),(9,t8064)])
theorem t3072_ok : checkTreeNode 12 85 6 [1,0,4,0,0,5,3,0,0,0,2] [] [] t3072 = true := by
  dsimp only [t3072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8058_ok,t8059_ok,t8060_ok,t8061_ok,t8062_ok,t8063_ok,t8064_ok]
  decide +kernel
def t3071 : CertTree := (.branch false t8051 [(1,t8052),(3,t8053),(5,t8054),(7,t8055),(8,t8056),(9,t8057)])
theorem t3071_ok : checkTreeNode 12 85 6 [1,0,4,0,5,0,3,0,0,0,2] [] [] t3071 = true := by
  dsimp only [t3071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8051_ok,t8052_ok,t8053_ok,t8054_ok,t8055_ok,t8056_ok,t8057_ok]
  decide +kernel
def t3070 : CertTree := (.branch false t8044 [(1,t8045),(4,t8046),(5,t8047),(7,t8048),(8,t8049),(9,t8050)])
theorem t3070_ok : checkTreeNode 12 85 6 [1,0,4,5,0,0,3,0,0,0,2] [] [] t3070 = true := by
  dsimp only [t3070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8044_ok,t8045_ok,t8046_ok,t8047_ok,t8048_ok,t8049_ok,t8050_ok]
  decide +kernel
end Pure12L85
