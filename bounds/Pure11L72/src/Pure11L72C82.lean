import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229888 : CertTree := (.conflictDup 0 4 6 10)
theorem t229888_ok : checkTreeNode 11 72 18 [1,10,3,17,2,6,15,4,5,7] [] [] t229888 = true := by
  decide +kernel
def t229887 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229887_ok : checkTreeNode 11 72 18 [1,10,3,0,2,6,15,4,5,7] [17] [] t229887 = true := by
  decide +kernel
def t228613 : CertTree := (.branch false t229887 [(3,t229888)])
theorem t228613_ok : checkTreeNode 11 72 17 [1,10,3,0,2,6,15,4,5,7] [] [] t228613 = true := by
  dsimp only [t228613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229887_ok,t229888_ok]
  decide +kernel
def t226074 : CertTree := (.conflictDup 3 5 7 9)
theorem t226074_ok : checkTreeNode 11 72 16 [1,7,3,15,2,12,6,13,4,5] [] [] t226074 = true := by
  decide +kernel
def t226073 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t226073_ok : checkTreeNode 11 72 16 [1,7,3,0,2,12,6,13,4,5] [15] [] t226073 = true := by
  decide +kernel
def t226072 : CertTree := (.conflictDup 3 5 7 9)
theorem t226072_ok : checkTreeNode 11 72 16 [1,8,3,15,2,5,14,13,4,6] [] [] t226072 = true := by
  decide +kernel
def t226071 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t226071_ok : checkTreeNode 11 72 16 [1,8,3,0,2,5,14,13,4,6] [15] [] t226071 = true := by
  decide +kernel
def t226070 : CertTree := (.advance 7 10 t228613)
theorem t226070_ok : checkTreeNode 11 72 16 [1,10,3,0,2,6,15,4,5,7] [] [] t226070 = true := by
  dsimp only [t226070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228613_ok]
  decide +kernel
def t226069 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t226069_ok : checkTreeNode 11 72 16 [1,10,3,15,2,6,0,4,5,7] [] [] t226069 = true := by
  decide +kernel
def t226068 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t226068_ok : checkTreeNode 11 72 16 [1,10,3,0,2,6,0,4,5,7] [15] [] t226068 = true := by
  decide +kernel
def t220836 : CertTree := (.branch false t226073 [(3,t226074)])
theorem t220836_ok : checkTreeNode 11 72 15 [1,7,3,0,2,12,6,13,4,5] [] [] t220836 = true := by
  dsimp only [t220836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226073_ok,t226074_ok]
  decide +kernel
def t220835 : CertTree := (.conflictDup 4 7 7 9)
theorem t220835_ok : checkTreeNode 11 72 15 [1,6,3,0,2,11,5,14,4,8] [] [] t220835 = true := by
  decide +kernel
def t220834 : CertTree := (.conflictDup 3 5 5 7)
theorem t220834_ok : checkTreeNode 11 72 15 [1,6,3,14,2,11,5,0,4,8] [] [] t220834 = true := by
  decide +kernel
def t220833 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t220833_ok : checkTreeNode 11 72 15 [1,6,3,0,2,11,5,0,4,8] [14] [] t220833 = true := by
  decide +kernel
def t220832 : CertTree := (.branch false t226071 [(3,t226072)])
theorem t220832_ok : checkTreeNode 11 72 15 [1,8,3,0,2,5,14,13,4,6] [] [] t220832 = true := by
  dsimp only [t220832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226071_ok,t226072_ok]
  decide +kernel
def t220831 : CertTree := (.conflictDup 2 4 7 9)
theorem t220831_ok : checkTreeNode 11 72 15 [1,8,3,14,2,5,0,13,4,6] [] [] t220831 = true := by
  decide +kernel
def t220830 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t220830_ok : checkTreeNode 11 72 15 [1,8,3,0,2,5,0,13,4,6] [14] [] t220830 = true := by
  decide +kernel
def t220829 : CertTree := (.conflictDup 5 7 7 9)
theorem t220829_ok : checkTreeNode 11 72 15 [1,8,3,0,2,5,13,14,4,6] [] [] t220829 = true := by
  decide +kernel
def t220828 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t220828_ok : checkTreeNode 11 72 15 [1,8,3,14,2,5,13,0,4,6] [] [] t220828 = true := by
  decide +kernel
def t220827 : CertTree := (.dual 4 [(1,p 0xa4202908),(1,p 0x84202908)] [])
theorem t220827_ok : checkTreeNode 11 72 15 [1,8,3,0,2,5,13,0,4,6] [14] [] t220827 = true := by
  decide +kernel
def t220826 : CertTree := (.conflictDup 5 7 8 10)
theorem t220826_ok : checkTreeNode 11 72 15 [1,6,3,0,2,11,8,4,14,5] [] [] t220826 = true := by
  decide +kernel
def t220825 : CertTree := (.conflictDup 1 4 5 8)
theorem t220825_ok : checkTreeNode 11 72 15 [1,6,3,14,2,11,8,4,0,5] [] [] t220825 = true := by
  decide +kernel
def t220824 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t220824_ok : checkTreeNode 11 72 15 [1,6,3,0,2,11,8,4,0,5] [14] [] t220824 = true := by
  decide +kernel
def t220823 : CertTree := (.branch false t226068 [(3,t226069),(6,t226070)])
theorem t220823_ok : checkTreeNode 11 72 15 [1,10,3,0,2,6,0,4,5,7] [] [] t220823 = true := by
  dsimp only [t220823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226068_ok,t226069_ok,t226070_ok]
  decide +kernel
def t208894 : CertTree := (.conflictDup 4 7 7 10)
theorem t208894_ok : checkTreeNode 11 72 14 [1,7,3,0,2,13,6,12,4,5] [] [] t208894 = true := by
  decide +kernel
def t208893 : CertTree := (.conflictDup 2 4 7 9)
theorem t208893_ok : checkTreeNode 11 72 14 [1,7,3,13,2,0,6,12,4,5] [] [] t208893 = true := by
  decide +kernel
def t208892 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t208892_ok : checkTreeNode 11 72 14 [1,7,3,0,2,0,6,12,4,5] [13] [] t208892 = true := by
  decide +kernel
def t208891 : CertTree := (.advance 4 6 t220836)
theorem t208891_ok : checkTreeNode 11 72 14 [1,7,3,0,2,12,6,13,4,5] [] [] t208891 = true := by
  dsimp only [t208891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220836_ok]
  decide +kernel
def t208890 : CertTree := (.conflictDup 2 5 5 7)
theorem t208890_ok : checkTreeNode 11 72 14 [1,7,3,13,2,12,6,0,4,5] [] [] t208890 = true := by
  decide +kernel
def t208889 : CertTree := (.dual 6 [(1,p 0x54941c58a41842082102)] [])
theorem t208889_ok : checkTreeNode 11 72 14 [1,7,3,0,2,12,6,0,4,5] [13] [] t208889 = true := by
  decide +kernel
def t208888 : CertTree := (.conflictDup 4 6 7 9)
theorem t208888_ok : checkTreeNode 11 72 14 [1,6,3,0,2,13,5,11,4,8] [] [] t208888 = true := by
  decide +kernel
def t208887 : CertTree := (.conflictDup 0 4 7 10)
theorem t208887_ok : checkTreeNode 11 72 14 [1,6,3,13,2,0,5,11,4,8] [] [] t208887 = true := by
  decide +kernel
def t208886 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t208886_ok : checkTreeNode 11 72 14 [1,6,3,0,2,0,5,11,4,8] [13] [] t208886 = true := by
  decide +kernel
def t208885 : CertTree := (.branch false t220833 [(3,t220834),(7,t220835)])
theorem t208885_ok : checkTreeNode 11 72 14 [1,6,3,0,2,11,5,0,4,8] [] [] t208885 = true := by
  dsimp only [t208885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220833_ok,t220834_ok,t220835_ok]
  decide +kernel
def t208884 : CertTree := (.branch false t220830 [(3,t220831),(6,t220832)])
theorem t208884_ok : checkTreeNode 11 72 14 [1,8,3,0,2,5,0,13,4,6] [] [] t208884 = true := by
  dsimp only [t208884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220830_ok,t220831_ok,t220832_ok]
  decide +kernel
def t208883 : CertTree := (.branch false t220827 [(3,t220828),(7,t220829)])
theorem t208883_ok : checkTreeNode 11 72 14 [1,8,3,0,2,5,13,0,4,6] [] [] t208883 = true := by
  dsimp only [t208883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220827_ok,t220828_ok,t220829_ok]
  decide +kernel
def t208882 : CertTree := (.dual 4 [(1,p 0xa9e39cc),(1,p 0x89e39cc)] [])
theorem t208882_ok : checkTreeNode 11 72 14 [1,8,3,13,2,5,0,0,4,6] [] [] t208882 = true := by
  decide +kernel
def t208881 : CertTree := (.dual 4 [(1,p 0x2508162906),(2,p 0x4210)] [])
theorem t208881_ok : checkTreeNode 11 72 14 [1,8,3,0,2,5,0,0,4,6] [13] [] t208881 = true := by
  decide +kernel
def t208880 : CertTree := (.conflictDup 4 6 7 9)
theorem t208880_ok : checkTreeNode 11 72 14 [1,6,3,0,2,13,8,4,11,5] [] [] t208880 = true := by
  decide +kernel
def t208879 : CertTree := (.conflictDup 2 4 8 10)
theorem t208879_ok : checkTreeNode 11 72 14 [1,6,3,13,2,0,8,4,11,5] [] [] t208879 = true := by
  decide +kernel
def t208878 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t208878_ok : checkTreeNode 11 72 14 [1,6,3,0,2,0,8,4,11,5] [13] [] t208878 = true := by
  decide +kernel
def t208877 : CertTree := (.branch false t220824 [(3,t220825),(8,t220826)])
theorem t208877_ok : checkTreeNode 11 72 14 [1,6,3,0,2,11,8,4,0,5] [] [] t208877 = true := by
  dsimp only [t208877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220824_ok,t220825_ok,t220826_ok]
  decide +kernel
def t208876 : CertTree := (.advance 0 3 t220823)
theorem t208876_ok : checkTreeNode 11 72 14 [1,10,3,0,2,6,0,4,5,7] [] [] t208876 = true := by
  dsimp only [t208876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220823_ok]
  decide +kernel
def t208875 : CertTree := (.conflictDup 4 7 7 10)
theorem t208875_ok : checkTreeNode 11 72 14 [1,8,3,0,2,5,13,4,10,6] [] [] t208875 = true := by
  decide +kernel
def t208874 : CertTree := (.conflictDup 2 4 8 10)
theorem t208874_ok : checkTreeNode 11 72 14 [1,8,3,13,2,5,0,4,10,6] [] [] t208874 = true := by
  decide +kernel
def t208873 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t208873_ok : checkTreeNode 11 72 14 [1,8,3,0,2,5,0,4,10,6] [13] [] t208873 = true := by
  decide +kernel
def t186120 : CertTree := (.branch false t208892 [(3,t208893),(5,t208894)])
theorem t186120_ok : checkTreeNode 11 72 13 [1,7,3,0,2,0,6,12,4,5] [] [] t186120 = true := by
  dsimp only [t186120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208892_ok,t208893_ok,t208894_ok]
  decide +kernel
def t186119 : CertTree := (.branch false t208889 [(3,t208890),(7,t208891)])
theorem t186119_ok : checkTreeNode 11 72 13 [1,7,3,0,2,12,6,0,4,5] [] [] t186119 = true := by
  dsimp only [t186119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208889_ok,t208890_ok,t208891_ok]
  decide +kernel
def t186118 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t186118_ok : checkTreeNode 11 72 13 [1,7,3,12,2,0,6,0,4,5] [] [] t186118 = true := by
  decide +kernel
def t186117 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t186117_ok : checkTreeNode 11 72 13 [1,7,3,0,2,0,6,0,4,5] [12] [] t186117 = true := by
  decide +kernel
def t186116 : CertTree := (.branch false t208886 [(3,t208887),(5,t208888)])
theorem t186116_ok : checkTreeNode 11 72 13 [1,6,3,0,2,0,5,11,4,8] [] [] t186116 = true := by
  dsimp only [t186116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208886_ok,t208887_ok,t208888_ok]
  decide +kernel
def t186115 : CertTree := (.advance 4 6 t208885)
theorem t186115_ok : checkTreeNode 11 72 13 [1,6,3,0,2,11,5,0,4,8] [] [] t186115 = true := by
  dsimp only [t186115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208885_ok]
  decide +kernel
def t186114 : CertTree := (.branch false t208881 [(3,t208882),(6,t208883),(7,t208884)])
theorem t186114_ok : checkTreeNode 11 72 13 [1,8,3,0,2,5,0,0,4,6] [] [] t186114 = true := by
  dsimp only [t186114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208881_ok,t208882_ok,t208883_ok,t208884_ok]
  decide +kernel
def t186113 : CertTree := (.branch false t208878 [(3,t208879),(5,t208880)])
theorem t186113_ok : checkTreeNode 11 72 13 [1,6,3,0,2,0,8,4,11,5] [] [] t186113 = true := by
  dsimp only [t186113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208878_ok,t208879_ok,t208880_ok]
  decide +kernel
def t186112 : CertTree := (.advance 4 6 t208877)
theorem t186112_ok : checkTreeNode 11 72 13 [1,6,3,0,2,11,8,4,0,5] [] [] t186112 = true := by
  dsimp only [t186112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208877_ok]
  decide +kernel
def t186111 : CertTree := (.advance 1 3 t208876)
theorem t186111_ok : checkTreeNode 11 72 13 [1,10,3,0,2,6,0,4,5,7] [] [] t186111 = true := by
  dsimp only [t186111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208876_ok]
  decide +kernel
def t186110 : CertTree := (.branch false t208873 [(3,t208874),(6,t208875)])
theorem t186110_ok : checkTreeNode 11 72 13 [1,8,3,0,2,5,0,4,10,6] [] [] t186110 = true := by
  dsimp only [t186110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208873_ok,t208874_ok,t208875_ok]
  decide +kernel
def t154734 : CertTree := (.branch false t186117 [(3,t186118),(5,t186119),(7,t186120)])
theorem t154734_ok : checkTreeNode 11 72 12 [1,7,3,0,2,0,6,0,4,5] [] [] t154734 = true := by
  dsimp only [t154734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186117_ok,t186118_ok,t186119_ok,t186120_ok]
  decide +kernel
def t154733 : CertTree := (.advance 8 10 t186116)
theorem t154733_ok : checkTreeNode 11 72 12 [1,6,3,0,2,0,5,11,4,8] [] [] t154733 = true := by
  dsimp only [t154733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186116_ok]
  decide +kernel
def t154732 : CertTree := (.advance 8 10 t186115)
theorem t154732_ok : checkTreeNode 11 72 12 [1,6,3,0,2,11,5,0,4,8] [] [] t154732 = true := by
  dsimp only [t154732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186115_ok]
  decide +kernel
def t154731 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t154731_ok : checkTreeNode 11 72 12 [1,6,3,11,2,0,5,0,4,8] [] [] t154731 = true := by
  decide +kernel
def t154730 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t154730_ok : checkTreeNode 11 72 12 [1,6,3,0,2,0,5,0,4,8] [11] [] t154730 = true := by
  decide +kernel
def t154729 : CertTree := (.advance 0 3 t186114)
theorem t154729_ok : checkTreeNode 11 72 12 [1,8,3,0,2,5,0,0,4,6] [] [] t154729 = true := by
  dsimp only [t154729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186114_ok]
  decide +kernel
def t154728 : CertTree := (.advance 6 8 t186113)
theorem t154728_ok : checkTreeNode 11 72 12 [1,6,3,0,2,0,8,4,11,5] [] [] t154728 = true := by
  dsimp only [t154728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186113_ok]
  decide +kernel
def t154727 : CertTree := (.advance 6 8 t186112)
theorem t154727_ok : checkTreeNode 11 72 12 [1,6,3,0,2,11,8,4,0,5] [] [] t154727 = true := by
  dsimp only [t154727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186112_ok]
  decide +kernel
def t154726 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t154726_ok : checkTreeNode 11 72 12 [1,6,3,11,2,0,8,4,0,5] [] [] t154726 = true := by
  decide +kernel
def t154725 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t154725_ok : checkTreeNode 11 72 12 [1,6,3,0,2,0,8,4,0,5] [11] [] t154725 = true := by
  decide +kernel
def t154724 : CertTree := (.advance 8 10 t186111)
theorem t154724_ok : checkTreeNode 11 72 12 [1,10,3,0,2,6,0,4,5,7] [] [] t154724 = true := by
  dsimp only [t154724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186111_ok]
  decide +kernel
def t154723 : CertTree := (.advance 0 3 t186110)
theorem t154723_ok : checkTreeNode 11 72 12 [1,8,3,0,2,5,0,4,10,6] [] [] t154723 = true := by
  dsimp only [t154723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186110_ok]
  decide +kernel
def t117129 : CertTree := (.advance 0 3 t154734)
theorem t117129_ok : checkTreeNode 11 72 11 [1,7,3,0,2,0,6,0,4,5] [] [] t117129 = true := by
  dsimp only [t117129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154734_ok]
  decide +kernel
def t117128 : CertTree := (.conflictDup 5 7 7 10)
theorem t117128_ok : checkTreeNode 11 72 11 [1,0,3,0,2,6,10,7,4,5] [] [] t117128 = true := by
  decide +kernel
def t117127 : CertTree := (.dual 10000 [(1429,p 0x2239cc1ce50e1882),(1428,p 0x1e39cc1ce50e1082)] [])
theorem t117127_ok : checkTreeNode 11 72 11 [1,0,3,10,2,6,0,7,4,5] [] [] t117127 = true := by
  decide +kernel
def t117126 : CertTree := (.conflictDup 0 2 7 9)
theorem t117126_ok : checkTreeNode 11 72 11 [1,10,3,0,2,6,0,7,4,5] [] [] t117126 = true := by
  decide +kernel
def t117125 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t117125_ok : checkTreeNode 11 72 11 [1,0,3,0,2,6,0,7,4,5] [10] [] t117125 = true := by
  decide +kernel
def t117124 : CertTree := (.dual 8 [(1,p 0xd14830e1882),(1,p 0xb10830e1882)] [])
theorem t117124_ok : checkTreeNode 11 72 11 [1,0,3,0,2,6,7,10,4,5] [] [] t117124 = true := by
  decide +kernel
def t117123 : CertTree := (.conflictDup 2 4 5 7)
theorem t117123_ok : checkTreeNode 11 72 11 [1,0,3,10,2,6,7,0,4,5] [] [] t117123 = true := by
  decide +kernel
def t117122 : CertTree := (.conflictDup 1 3 5 7)
theorem t117122_ok : checkTreeNode 11 72 11 [1,10,3,0,2,6,7,0,4,5] [] [] t117122 = true := by
  decide +kernel
def t117121 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t117121_ok : checkTreeNode 11 72 11 [1,0,3,0,2,6,7,0,4,5] [10] [] t117121 = true := by
  decide +kernel
def t117120 : CertTree := (.conflictDup 5 7 7 10)
theorem t117120_ok : checkTreeNode 11 72 11 [1,0,3,0,2,6,10,5,4,7] [] [] t117120 = true := by
  decide +kernel
def t117119 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t117119_ok : checkTreeNode 11 72 11 [1,0,3,10,2,6,0,5,4,7] [] [] t117119 = true := by
  decide +kernel
def t117118 : CertTree := (.conflictDup 0 2 8 10)
theorem t117118_ok : checkTreeNode 11 72 11 [1,10,3,0,2,6,0,5,4,7] [] [] t117118 = true := by
  decide +kernel
def t117117 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t117117_ok : checkTreeNode 11 72 11 [1,0,3,0,2,6,0,5,4,7] [10] [] t117117 = true := by
  decide +kernel
def t117116 : CertTree := (.branch false t154730 [(3,t154731),(5,t154732),(7,t154733)])
theorem t117116_ok : checkTreeNode 11 72 11 [1,6,3,0,2,0,5,0,4,8] [] [] t117116 = true := by
  dsimp only [t117116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154730_ok,t154731_ok,t154732_ok,t154733_ok]
  decide +kernel
def t117115 : CertTree := (.advance 1 3 t154729)
theorem t117115_ok : checkTreeNode 11 72 11 [1,8,3,0,2,5,0,0,4,6] [] [] t117115 = true := by
  dsimp only [t117115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154729_ok]
  decide +kernel
def t117114 : CertTree := (.branch false t154725 [(3,t154726),(5,t154727),(8,t154728)])
theorem t117114_ok : checkTreeNode 11 72 11 [1,6,3,0,2,0,8,4,0,5] [] [] t117114 = true := by
  dsimp only [t117114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154725_ok,t154726_ok,t154727_ok,t154728_ok]
  decide +kernel
def t117113 : CertTree := (.conflictDup 5 7 7 10)
theorem t117113_ok : checkTreeNode 11 72 11 [1,0,3,0,2,6,10,4,5,7] [] [] t117113 = true := by
  decide +kernel
def t117112 : CertTree := (.conflictDup 3 5 8 10)
theorem t117112_ok : checkTreeNode 11 72 11 [1,0,3,10,2,6,0,4,5,7] [] [] t117112 = true := by
  decide +kernel
def t117111 : CertTree := (.advance 0 2 t154724)
theorem t117111_ok : checkTreeNode 11 72 11 [1,10,3,0,2,6,0,4,5,7] [] [] t117111 = true := by
  dsimp only [t117111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154724_ok]
  decide +kernel
def t117110 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t117110_ok : checkTreeNode 11 72 11 [1,0,3,0,2,6,0,4,5,7] [10] [] t117110 = true := by
  decide +kernel
def t117109 : CertTree := (.advance 1 3 t154723)
theorem t117109_ok : checkTreeNode 11 72 11 [1,8,3,0,2,5,0,4,10,6] [] [] t117109 = true := by
  dsimp only [t117109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154723_ok]
  decide +kernel
def t117108 : CertTree := (.dual 9998 [(769,p 0x2a5250292712930949478c41862083102),(3846,p 0x4a52)] [])
theorem t117108_ok : checkTreeNode 11 72 11 [1,8,3,0,2,5,10,4,0,6] [] [] t117108 = true := by
  decide +kernel
def t117107 : CertTree := (.conflictDup 0 3 3 5)
theorem t117107_ok : checkTreeNode 11 72 11 [1,8,3,10,2,5,0,4,0,6] [] [] t117107 = true := by
  decide +kernel
def t117106 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t117106_ok : checkTreeNode 11 72 11 [1,8,3,0,2,5,0,4,0,6] [10] [] t117106 = true := by
  decide +kernel
def t78618 : CertTree := (.advance 1 3 t117129)
theorem t78618_ok : checkTreeNode 11 72 10 [1,7,3,0,2,0,6,0,4,5] [] [] t78618 = true := by
  dsimp only [t78618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117129_ok]
  decide +kernel
def t78617 : CertTree := (.branch false t117125 [(1,t117126),(3,t117127),(6,t117128)])
theorem t78617_ok : checkTreeNode 11 72 10 [1,0,3,0,2,6,0,7,4,5] [] [] t78617 = true := by
  dsimp only [t78617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117125_ok,t117126_ok,t117127_ok,t117128_ok]
  decide +kernel
def t78616 : CertTree := (.branch false t117121 [(1,t117122),(3,t117123),(7,t117124)])
theorem t78616_ok : checkTreeNode 11 72 10 [1,0,3,0,2,6,7,0,4,5] [] [] t78616 = true := by
  dsimp only [t78616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117121_ok,t117122_ok,t117123_ok,t117124_ok]
  decide +kernel
def t78615 : CertTree := (.branch false t117117 [(1,t117118),(3,t117119),(6,t117120)])
theorem t78615_ok : checkTreeNode 11 72 10 [1,0,3,0,2,6,0,5,4,7] [] [] t78615 = true := by
  dsimp only [t78615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117117_ok,t117118_ok,t117119_ok,t117120_ok]
  decide +kernel
def t78614 : CertTree := (.advance 0 3 t117116)
theorem t78614_ok : checkTreeNode 11 72 10 [1,6,3,0,2,0,5,0,4,8] [] [] t78614 = true := by
  dsimp only [t78614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117116_ok]
  decide +kernel
def t78613 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t78613_ok : checkTreeNode 11 72 10 [1,0,3,0,2,5,9,8,4,6] [] [] t78613 = true := by
  decide +kernel
def t78612 : CertTree := (.conflictDup 2 4 7 9)
theorem t78612_ok : checkTreeNode 11 72 10 [1,0,3,9,2,5,0,8,4,6] [] [] t78612 = true := by
  decide +kernel
def t78611 : CertTree := (.conflictDup 0 2 8 10)
theorem t78611_ok : checkTreeNode 11 72 10 [1,9,3,0,2,5,0,8,4,6] [] [] t78611 = true := by
  decide +kernel
def t78610 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t78610_ok : checkTreeNode 11 72 10 [1,0,3,0,2,5,0,8,4,6] [9] [] t78610 = true := by
  decide +kernel
def t78609 : CertTree := (.conflictDup 5 7 7 9)
theorem t78609_ok : checkTreeNode 11 72 10 [1,0,3,0,2,5,8,9,4,6] [] [] t78609 = true := by
  decide +kernel
def t78608 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t78608_ok : checkTreeNode 11 72 10 [1,0,3,9,2,5,8,0,4,6] [] [] t78608 = true := by
  decide +kernel
def t78607 : CertTree := (.conflictDup 0 2 8 10)
theorem t78607_ok : checkTreeNode 11 72 10 [1,9,3,0,2,5,8,0,4,6] [] [] t78607 = true := by
  decide +kernel
def t78606 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t78606_ok : checkTreeNode 11 72 10 [1,0,3,0,2,5,8,0,4,6] [9] [] t78606 = true := by
  decide +kernel
def t78605 : CertTree := (.advance 8 10 t117115)
theorem t78605_ok : checkTreeNode 11 72 10 [1,8,3,0,2,5,0,0,4,6] [] [] t78605 = true := by
  dsimp only [t78605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117115_ok]
  decide +kernel
def t78604 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t78604_ok : checkTreeNode 11 72 10 [1,0,3,0,2,5,9,6,4,8] [] [] t78604 = true := by
  decide +kernel
def t78603 : CertTree := (.conflictDup 2 4 8 10)
theorem t78603_ok : checkTreeNode 11 72 10 [1,0,3,9,2,5,0,6,4,8] [] [] t78603 = true := by
  decide +kernel
def t78602 : CertTree := (.conflictDup 1 3 8 10)
theorem t78602_ok : checkTreeNode 11 72 10 [1,9,3,0,2,5,0,6,4,8] [] [] t78602 = true := by
  decide +kernel
def t78601 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t78601_ok : checkTreeNode 11 72 10 [1,0,3,0,2,5,0,6,4,8] [9] [] t78601 = true := by
  decide +kernel
def t78600 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t78600_ok : checkTreeNode 11 72 10 [1,0,3,0,2,6,9,4,7,5] [] [] t78600 = true := by
  decide +kernel
def t78599 : CertTree := (.conflictDup 2 4 8 10)
theorem t78599_ok : checkTreeNode 11 72 10 [1,0,3,9,2,6,0,4,7,5] [] [] t78599 = true := by
  decide +kernel
def t78598 : CertTree := (.conflictDup 1 3 8 10)
theorem t78598_ok : checkTreeNode 11 72 10 [1,9,3,0,2,6,0,4,7,5] [] [] t78598 = true := by
  decide +kernel
def t78597 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t78597_ok : checkTreeNode 11 72 10 [1,0,3,0,2,6,0,4,7,5] [9] [] t78597 = true := by
  decide +kernel
def t78596 : CertTree := (.advance 0 3 t117114)
theorem t78596_ok : checkTreeNode 11 72 10 [1,6,3,0,2,0,8,4,0,5] [] [] t78596 = true := by
  dsimp only [t78596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117114_ok]
  decide +kernel
def t78595 : CertTree := (.branch false t117110 [(1,t117111),(3,t117112),(6,t117113)])
theorem t78595_ok : checkTreeNode 11 72 10 [1,0,3,0,2,6,0,4,5,7] [] [] t78595 = true := by
  dsimp only [t78595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117110_ok,t117111_ok,t117112_ok,t117113_ok]
  decide +kernel
def t78594 : CertTree := (.conflictDup 5 7 8 10)
theorem t78594_ok : checkTreeNode 11 72 10 [1,0,3,0,2,5,9,4,8,6] [] [] t78594 = true := by
  decide +kernel
def t78593 : CertTree := (.conflictDup 2 5 8 10)
theorem t78593_ok : checkTreeNode 11 72 10 [1,0,3,9,2,5,0,4,8,6] [] [] t78593 = true := by
  decide +kernel
def t78592 : CertTree := (.conflictDup 1 3 7 9)
theorem t78592_ok : checkTreeNode 11 72 10 [1,9,3,0,2,5,0,4,8,6] [] [] t78592 = true := by
  decide +kernel
def t78591 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t78591_ok : checkTreeNode 11 72 10 [1,0,3,0,2,5,0,4,8,6] [9] [] t78591 = true := by
  decide +kernel
def t78590 : CertTree := (.branch false t117106 [(3,t117107),(6,t117108),(8,t117109)])
theorem t78590_ok : checkTreeNode 11 72 10 [1,8,3,0,2,5,0,4,0,6] [] [] t78590 = true := by
  dsimp only [t78590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117106_ok,t117107_ok,t117108_ok,t117109_ok]
  decide +kernel
def t45198 : CertTree := (.advance 8 10 t78618)
theorem t45198_ok : checkTreeNode 11 72 9 [1,7,3,0,2,0,6,0,4,5] [] [] t45198 = true := by
  dsimp only [t45198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78618_ok]
  decide +kernel
def t45197 : CertTree := (.advance 8 10 t78617)
theorem t45197_ok : checkTreeNode 11 72 9 [1,0,3,0,2,6,0,7,4,5] [] [] t45197 = true := by
  dsimp only [t45197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78617_ok]
  decide +kernel
def t45196 : CertTree := (.advance 8 10 t78616)
theorem t45196_ok : checkTreeNode 11 72 9 [1,0,3,0,2,6,7,0,4,5] [] [] t45196 = true := by
  dsimp only [t45196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78616_ok]
  decide +kernel
def t45195 : CertTree := (.advance 7 9 t78615)
theorem t45195_ok : checkTreeNode 11 72 9 [1,0,3,0,2,6,0,5,4,7] [] [] t45195 = true := by
  dsimp only [t45195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78615_ok]
  decide +kernel
def t45194 : CertTree := (.conflictDup 5 7 7 9)
theorem t45194_ok : checkTreeNode 11 72 9 [1,0,3,0,2,7,5,8,4,6] [] [] t45194 = true := by
  decide +kernel
def t45193 : CertTree := (.conflictDup 3 5 8 10)
theorem t45193_ok : checkTreeNode 11 72 9 [1,0,3,8,2,7,5,0,4,6] [] [] t45193 = true := by
  decide +kernel
def t45192 : CertTree := (.conflictDup 0 3 5 7)
theorem t45192_ok : checkTreeNode 11 72 9 [1,8,3,0,2,7,5,0,4,6] [] [] t45192 = true := by
  decide +kernel
def t45191 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t45191_ok : checkTreeNode 11 72 9 [1,0,3,0,2,7,5,0,4,6] [8] [] t45191 = true := by
  decide +kernel
def t45190 : CertTree := (.advance 1 3 t78614)
theorem t45190_ok : checkTreeNode 11 72 9 [1,6,3,0,2,0,5,0,4,8] [] [] t45190 = true := by
  dsimp only [t45190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78614_ok]
  decide +kernel
def t45189 : CertTree := (.dual 2 [(1,p 0x2a52923463142908)] [])
theorem t45189_ok : checkTreeNode 11 72 9 [1,6,3,0,2,0,5,8,4,0] [] [] t45189 = true := by
  decide +kernel
def t45188 : CertTree := (.conflictDup 0 3 4 6)
theorem t45188_ok : checkTreeNode 11 72 9 [1,6,3,0,2,8,5,0,4,0] [] [] t45188 = true := by
  decide +kernel
def t45187 : CertTree := (.conflictDup 0 3 3 5)
theorem t45187_ok : checkTreeNode 11 72 9 [1,6,3,8,2,0,5,0,4,0] [] [] t45187 = true := by
  decide +kernel
def t45186 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t45186_ok : checkTreeNode 11 72 9 [1,6,3,0,2,0,5,0,4,0] [8] [] t45186 = true := by
  decide +kernel
def t45185 : CertTree := (.branch false t78610 [(1,t78611),(3,t78612),(6,t78613)])
theorem t45185_ok : checkTreeNode 11 72 9 [1,0,3,0,2,5,0,8,4,6] [] [] t45185 = true := by
  dsimp only [t45185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78610_ok,t78611_ok,t78612_ok,t78613_ok]
  decide +kernel
def t45184 : CertTree := (.branch false t78606 [(1,t78607),(3,t78608),(7,t78609)])
theorem t45184_ok : checkTreeNode 11 72 9 [1,0,3,0,2,5,8,0,4,6] [] [] t45184 = true := by
  dsimp only [t45184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78606_ok,t78607_ok,t78608_ok,t78609_ok]
  decide +kernel
def t45183 : CertTree := (.conflictDup 3 5 8 10)
theorem t45183_ok : checkTreeNode 11 72 9 [1,0,3,8,2,5,0,0,4,6] [] [] t45183 = true := by
  decide +kernel
def t45182 : CertTree := (.advance 0 2 t78605)
theorem t45182_ok : checkTreeNode 11 72 9 [1,8,3,0,2,5,0,0,4,6] [] [] t45182 = true := by
  dsimp only [t45182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78605_ok]
  decide +kernel
def t45181 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t45181_ok : checkTreeNode 11 72 9 [1,0,3,0,2,5,0,0,4,6] [8] [] t45181 = true := by
  decide +kernel
def t45180 : CertTree := (.branch false t78601 [(1,t78602),(3,t78603),(6,t78604)])
theorem t45180_ok : checkTreeNode 11 72 9 [1,0,3,0,2,5,0,6,4,8] [] [] t45180 = true := by
  dsimp only [t45180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78601_ok,t78602_ok,t78603_ok,t78604_ok]
  decide +kernel
def t45179 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t45179_ok : checkTreeNode 11 72 9 [1,0,3,0,2,5,8,6,4,0] [] [] t45179 = true := by
  decide +kernel
def t45178 : CertTree := (.conflictDup 3 5 7 9)
theorem t45178_ok : checkTreeNode 11 72 9 [1,0,3,8,2,5,0,6,4,0] [] [] t45178 = true := by
  decide +kernel
def t45177 : CertTree := (.dual 9998 [(769,p 0xa94a48a520a92730939478c41862083102),(1539,p 0xa52839ce)] [])
theorem t45177_ok : checkTreeNode 11 72 9 [1,8,3,0,2,5,0,6,4,0] [] [] t45177 = true := by
  decide +kernel
def t45176 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t45176_ok : checkTreeNode 11 72 9 [1,0,3,0,2,5,0,6,4,0] [8] [] t45176 = true := by
  decide +kernel
def t45175 : CertTree := (.conflictDup 5 7 7 10)
theorem t45175_ok : checkTreeNode 11 72 9 [1,0,3,0,2,7,8,4,6,5] [] [] t45175 = true := by
  decide +kernel
def t45174 : CertTree := (.conflictDup 2 4 8 10)
theorem t45174_ok : checkTreeNode 11 72 9 [1,0,3,8,2,7,0,4,6,5] [] [] t45174 = true := by
  decide +kernel
def t45173 : CertTree := (.conflictDup 1 3 8 10)
theorem t45173_ok : checkTreeNode 11 72 9 [1,8,3,0,2,7,0,4,6,5] [] [] t45173 = true := by
  decide +kernel
def t45172 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t45172_ok : checkTreeNode 11 72 9 [1,0,3,0,2,7,0,4,6,5] [8] [] t45172 = true := by
  decide +kernel
def t45171 : CertTree := (.branch false t78597 [(1,t78598),(3,t78599),(6,t78600)])
theorem t45171_ok : checkTreeNode 11 72 9 [1,0,3,0,2,6,0,4,7,5] [] [] t45171 = true := by
  dsimp only [t45171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78597_ok,t78598_ok,t78599_ok,t78600_ok]
  decide +kernel
def t45170 : CertTree := (.dual 4 [(1,p 0x44d18c5162106),(1,p 0x113463142108)] [])
theorem t45170_ok : checkTreeNode 11 72 9 [1,6,3,0,2,0,0,4,8,5] [] [] t45170 = true := by
  decide +kernel
def t45169 : CertTree := (.advance 1 3 t78596)
theorem t45169_ok : checkTreeNode 11 72 9 [1,6,3,0,2,0,8,4,0,5] [] [] t45169 = true := by
  dsimp only [t45169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78596_ok]
  decide +kernel
def t45168 : CertTree := (.conflictDup 0 3 4 6)
theorem t45168_ok : checkTreeNode 11 72 9 [1,6,3,0,2,8,0,4,0,5] [] [] t45168 = true := by
  decide +kernel
def t45167 : CertTree := (.conflictDup 0 3 3 5)
theorem t45167_ok : checkTreeNode 11 72 9 [1,6,3,8,2,0,0,4,0,5] [] [] t45167 = true := by
  decide +kernel
def t45166 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t45166_ok : checkTreeNode 11 72 9 [1,6,3,0,2,0,0,4,0,5] [8] [] t45166 = true := by
  decide +kernel
def t45165 : CertTree := (.advance 7 9 t78595)
theorem t45165_ok : checkTreeNode 11 72 9 [1,0,3,0,2,6,0,4,5,7] [] [] t45165 = true := by
  dsimp only [t45165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78595_ok]
  decide +kernel
def t45164 : CertTree := (.branch false t78591 [(1,t78592),(3,t78593),(6,t78594)])
theorem t45164_ok : checkTreeNode 11 72 9 [1,0,3,0,2,5,0,4,8,6] [] [] t45164 = true := by
  dsimp only [t45164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78591_ok,t78592_ok,t78593_ok,t78594_ok]
  decide +kernel
def t45163 : CertTree := (.dual 10000 [(714,p 0x54a4a0524e292614928f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t45163_ok : checkTreeNode 11 72 9 [1,0,3,0,2,5,8,4,0,6] [] [] t45163 = true := by
  decide +kernel
def t45162 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t45162_ok : checkTreeNode 11 72 9 [1,0,3,8,2,5,0,4,0,6] [] [] t45162 = true := by
  decide +kernel
def t45161 : CertTree := (.advance 0 2 t78590)
theorem t45161_ok : checkTreeNode 11 72 9 [1,8,3,0,2,5,0,4,0,6] [] [] t45161 = true := by
  dsimp only [t45161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78590_ok]
  decide +kernel
def t45160 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t45160_ok : checkTreeNode 11 72 9 [1,0,3,0,2,5,0,4,0,6] [8] [] t45160 = true := by
  decide +kernel
def t22232 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22232_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,7,6,4,5] [] [] t22232 = true := by
  decide +kernel
def t22231 : CertTree := (.conflictDup 4 6 8 10)
theorem t22231_ok : checkTreeNode 11 72 8 [1,0,3,0,2,7,0,6,4,5] [] [] t22231 = true := by
  decide +kernel
def t22230 : CertTree := (.conflictDup 3 5 8 10)
theorem t22230_ok : checkTreeNode 11 72 8 [1,0,3,7,2,0,0,6,4,5] [] [] t22230 = true := by
  decide +kernel
def t22229 : CertTree := (.conflictDup 1 3 7 9)
theorem t22229_ok : checkTreeNode 11 72 8 [1,7,3,0,2,0,0,6,4,5] [] [] t22229 = true := by
  decide +kernel
def t22228 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t22228_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,0,6,4,5] [7] [] t22228 = true := by
  decide +kernel
def t22227 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22227_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,6,7,4,5] [] [] t22227 = true := by
  decide +kernel
def t22226 : CertTree := (.conflictDup 4 6 8 10)
theorem t22226_ok : checkTreeNode 11 72 8 [1,0,3,0,2,7,6,0,4,5] [] [] t22226 = true := by
  decide +kernel
def t22225 : CertTree := (.conflictDup 3 5 8 10)
theorem t22225_ok : checkTreeNode 11 72 8 [1,0,3,7,2,0,6,0,4,5] [] [] t22225 = true := by
  decide +kernel
def t22224 : CertTree := (.advance 0 2 t45198)
theorem t22224_ok : checkTreeNode 11 72 8 [1,7,3,0,2,0,6,0,4,5] [] [] t22224 = true := by
  dsimp only [t22224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45198_ok]
  decide +kernel
def t22223 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t22223_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,6,0,4,5] [7] [] t22223 = true := by
  decide +kernel
def t22222 : CertTree := (.advance 4 6 t45197)
theorem t22222_ok : checkTreeNode 11 72 8 [1,0,3,0,2,6,0,7,4,5] [] [] t22222 = true := by
  dsimp only [t22222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45197_ok]
  decide +kernel
def t22221 : CertTree := (.advance 4 6 t45196)
theorem t22221_ok : checkTreeNode 11 72 8 [1,0,3,0,2,6,7,0,4,5] [] [] t22221 = true := by
  dsimp only [t22221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45196_ok]
  decide +kernel
def t22220 : CertTree := (.conflictDup 3 5 8 10)
theorem t22220_ok : checkTreeNode 11 72 8 [1,0,3,7,2,6,0,0,4,5] [] [] t22220 = true := by
  decide +kernel
def t22219 : CertTree := (.conflictDup 0 2 4 6)
theorem t22219_ok : checkTreeNode 11 72 8 [1,7,3,0,2,6,0,0,4,5] [] [] t22219 = true := by
  decide +kernel
def t22218 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t22218_ok : checkTreeNode 11 72 8 [1,0,3,0,2,6,0,0,4,5] [7] [] t22218 = true := by
  decide +kernel
def t22217 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22217_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,7,5,4,6] [] [] t22217 = true := by
  decide +kernel
def t22216 : CertTree := (.conflictDup 4 6 7 9)
theorem t22216_ok : checkTreeNode 11 72 8 [1,0,3,0,2,7,0,5,4,6] [] [] t22216 = true := by
  decide +kernel
def t22215 : CertTree := (.conflictDup 2 4 8 10)
theorem t22215_ok : checkTreeNode 11 72 8 [1,0,3,7,2,0,0,5,4,6] [] [] t22215 = true := by
  decide +kernel
def t22214 : CertTree := (.conflictDup 1 3 8 10)
theorem t22214_ok : checkTreeNode 11 72 8 [1,7,3,0,2,0,0,5,4,6] [] [] t22214 = true := by
  decide +kernel
def t22213 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t22213_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,0,5,4,6] [7] [] t22213 = true := by
  decide +kernel
def t22212 : CertTree := (.advance 4 6 t45195)
theorem t22212_ok : checkTreeNode 11 72 8 [1,0,3,0,2,6,0,5,4,7] [] [] t22212 = true := by
  dsimp only [t22212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45195_ok]
  decide +kernel
def t22211 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t22211_ok : checkTreeNode 11 72 8 [1,0,3,0,2,6,7,5,4,0] [] [] t22211 = true := by
  decide +kernel
def t22210 : CertTree := (.conflictDup 3 5 7 9)
theorem t22210_ok : checkTreeNode 11 72 8 [1,0,3,7,2,6,0,5,4,0] [] [] t22210 = true := by
  decide +kernel
def t22209 : CertTree := (.conflictDup 0 2 4 6)
theorem t22209_ok : checkTreeNode 11 72 8 [1,7,3,0,2,6,0,5,4,0] [] [] t22209 = true := by
  decide +kernel
def t22208 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t22208_ok : checkTreeNode 11 72 8 [1,0,3,0,2,6,0,5,4,0] [7] [] t22208 = true := by
  decide +kernel
def t22207 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22207_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,5,7,4,6] [] [] t22207 = true := by
  decide +kernel
def t22206 : CertTree := (.branch false t45191 [(1,t45192),(3,t45193),(7,t45194)])
theorem t22206_ok : checkTreeNode 11 72 8 [1,0,3,0,2,7,5,0,4,6] [] [] t22206 = true := by
  dsimp only [t22206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45191_ok,t45192_ok,t45193_ok,t45194_ok]
  decide +kernel
def t22205 : CertTree := (.conflictDup 2 4 8 10)
theorem t22205_ok : checkTreeNode 11 72 8 [1,0,3,7,2,0,5,0,4,6] [] [] t22205 = true := by
  decide +kernel
def t22204 : CertTree := (.conflictDup 1 3 8 10)
theorem t22204_ok : checkTreeNode 11 72 8 [1,7,3,0,2,0,5,0,4,6] [] [] t22204 = true := by
  decide +kernel
def t22203 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t22203_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,5,0,4,6] [7] [] t22203 = true := by
  decide +kernel
def t22202 : CertTree := (.branch false t45186 [(3,t45187),(5,t45188),(7,t45189),(9,t45190)])
theorem t22202_ok : checkTreeNode 11 72 8 [1,6,3,0,2,0,5,0,4,0] [] [] t22202 = true := by
  dsimp only [t22202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45186_ok,t45187_ok,t45188_ok,t45189_ok,t45190_ok]
  decide +kernel
def t22201 : CertTree := (.branch false t45181 [(1,t45182),(3,t45183),(6,t45184),(7,t45185)])
theorem t22201_ok : checkTreeNode 11 72 8 [1,0,3,0,2,5,0,0,4,6] [] [] t22201 = true := by
  dsimp only [t22201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45181_ok,t45182_ok,t45183_ok,t45184_ok,t45185_ok]
  decide +kernel
def t22200 : CertTree := (.branch false t45176 [(1,t45177),(3,t45178),(6,t45179),(9,t45180)])
theorem t22200_ok : checkTreeNode 11 72 8 [1,0,3,0,2,5,0,6,4,0] [] [] t22200 = true := by
  dsimp only [t22200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45176_ok,t45177_ok,t45178_ok,t45179_ok,t45180_ok]
  decide +kernel
def t22199 : CertTree := (.conflictDup 6 8 8 10)
theorem t22199_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,7,4,6,5] [] [] t22199 = true := by
  decide +kernel
def t22198 : CertTree := (.branch false t45172 [(1,t45173),(3,t45174),(6,t45175)])
theorem t22198_ok : checkTreeNode 11 72 8 [1,0,3,0,2,7,0,4,6,5] [] [] t22198 = true := by
  dsimp only [t22198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45172_ok,t45173_ok,t45174_ok,t45175_ok]
  decide +kernel
def t22197 : CertTree := (.conflictDup 2 4 7 9)
theorem t22197_ok : checkTreeNode 11 72 8 [1,0,3,7,2,0,0,4,6,5] [] [] t22197 = true := by
  decide +kernel
def t22196 : CertTree := (.conflictDup 0 3 8 10)
theorem t22196_ok : checkTreeNode 11 72 8 [1,7,3,0,2,0,0,4,6,5] [] [] t22196 = true := by
  decide +kernel
def t22195 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t22195_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,0,4,6,5] [7] [] t22195 = true := by
  decide +kernel
def t22194 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22194_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,6,4,7,5] [] [] t22194 = true := by
  decide +kernel
def t22193 : CertTree := (.dual 10004 [(455,p 0x2a5250292714930f1c83122082),(909,p 0x15292812938b14830e1882),(909,p 0x14948910830e1882)] [])
theorem t22193_ok : checkTreeNode 11 72 8 [1,0,3,0,2,7,6,4,0,5] [] [] t22193 = true := by
  decide +kernel
def t22192 : CertTree := (.conflictDup 2 4 6 8)
theorem t22192_ok : checkTreeNode 11 72 8 [1,0,3,7,2,0,6,4,0,5] [] [] t22192 = true := by
  decide +kernel
def t22191 : CertTree := (.conflictDup 1 3 6 8)
theorem t22191_ok : checkTreeNode 11 72 8 [1,7,3,0,2,0,6,4,0,5] [] [] t22191 = true := by
  decide +kernel
def t22190 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t22190_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,6,4,0,5] [7] [] t22190 = true := by
  decide +kernel
def t22189 : CertTree := (.advance 4 6 t45171)
theorem t22189_ok : checkTreeNode 11 72 8 [1,0,3,0,2,6,0,4,7,5] [] [] t22189 = true := by
  dsimp only [t22189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45171_ok]
  decide +kernel
def t22188 : CertTree := (.dual 10004 [(455,p 0x2a5250292714930f1c83122082),(909,p 0x15292812938b14830e1882),(909,p 0x14948910830e1882)] [])
theorem t22188_ok : checkTreeNode 11 72 8 [1,0,3,0,2,6,7,4,0,5] [] [] t22188 = true := by
  decide +kernel
def t22187 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t22187_ok : checkTreeNode 11 72 8 [1,0,3,7,2,6,0,4,0,5] [] [] t22187 = true := by
  decide +kernel
def t22186 : CertTree := (.conflictDup 0 2 4 6)
theorem t22186_ok : checkTreeNode 11 72 8 [1,7,3,0,2,6,0,4,0,5] [] [] t22186 = true := by
  decide +kernel
def t22185 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t22185_ok : checkTreeNode 11 72 8 [1,0,3,0,2,6,0,4,0,5] [7] [] t22185 = true := by
  decide +kernel
def t22184 : CertTree := (.branch false t45166 [(3,t45167),(5,t45168),(6,t45169),(8,t45170)])
theorem t22184_ok : checkTreeNode 11 72 8 [1,6,3,0,2,0,0,4,0,5] [] [] t22184 = true := by
  dsimp only [t22184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45166_ok,t45167_ok,t45168_ok,t45169_ok,t45170_ok]
  decide +kernel
def t22183 : CertTree := (.conflictDup 6 8 8 10)
theorem t22183_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,7,4,5,6] [] [] t22183 = true := by
  decide +kernel
def t22182 : CertTree := (.conflictDup 4 6 7 9)
theorem t22182_ok : checkTreeNode 11 72 8 [1,0,3,0,2,7,0,4,5,6] [] [] t22182 = true := by
  decide +kernel
def t22181 : CertTree := (.conflictDup 3 5 7 9)
theorem t22181_ok : checkTreeNode 11 72 8 [1,0,3,7,2,0,0,4,5,6] [] [] t22181 = true := by
  decide +kernel
def t22180 : CertTree := (.conflictDup 0 3 8 10)
theorem t22180_ok : checkTreeNode 11 72 8 [1,7,3,0,2,0,0,4,5,6] [] [] t22180 = true := by
  decide +kernel
def t22179 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t22179_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,0,4,5,6] [7] [] t22179 = true := by
  decide +kernel
def t22178 : CertTree := (.advance 4 6 t45165)
theorem t22178_ok : checkTreeNode 11 72 8 [1,0,3,0,2,6,0,4,5,7] [] [] t22178 = true := by
  dsimp only [t22178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45165_ok]
  decide +kernel
def t22177 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t22177_ok : checkTreeNode 11 72 8 [1,0,3,0,2,6,7,4,5,0] [] [] t22177 = true := by
  decide +kernel
def t22176 : CertTree := (.conflictDup 3 5 7 9)
theorem t22176_ok : checkTreeNode 11 72 8 [1,0,3,7,2,6,0,4,5,0] [] [] t22176 = true := by
  decide +kernel
def t22175 : CertTree := (.conflictDup 0 2 4 6)
theorem t22175_ok : checkTreeNode 11 72 8 [1,7,3,0,2,6,0,4,5,0] [] [] t22175 = true := by
  decide +kernel
def t22174 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t22174_ok : checkTreeNode 11 72 8 [1,0,3,0,2,6,0,4,5,0] [7] [] t22174 = true := by
  decide +kernel
def t22173 : CertTree := (.branch false t45160 [(1,t45161),(3,t45162),(6,t45163),(8,t45164)])
theorem t22173_ok : checkTreeNode 11 72 8 [1,0,3,0,2,5,0,4,0,6] [] [] t22173 = true := by
  dsimp only [t22173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45160_ok,t45161_ok,t45162_ok,t45163_ok,t45164_ok]
  decide +kernel
def t8456 : CertTree := (.branch false t22228 [(1,t22229),(3,t22230),(5,t22231),(6,t22232)])
theorem t8456_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,0,6,4,5] [] [] t8456 = true := by
  dsimp only [t8456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22228_ok,t22229_ok,t22230_ok,t22231_ok,t22232_ok]
  decide +kernel
def t8455 : CertTree := (.branch false t22223 [(1,t22224),(3,t22225),(5,t22226),(7,t22227)])
theorem t8455_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,6,0,4,5] [] [] t8455 = true := by
  dsimp only [t8455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22223_ok,t22224_ok,t22225_ok,t22226_ok,t22227_ok]
  decide +kernel
def t8454 : CertTree := (.branch false t22218 [(1,t22219),(3,t22220),(6,t22221),(7,t22222)])
theorem t8454_ok : checkTreeNode 11 72 7 [1,0,3,0,2,6,0,0,4,5] [] [] t8454 = true := by
  dsimp only [t8454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22218_ok,t22219_ok,t22220_ok,t22221_ok,t22222_ok]
  decide +kernel
def t8453 : CertTree := (.conflictDup 2 4 8 10)
theorem t8453_ok : checkTreeNode 11 72 7 [1,0,3,6,2,0,0,0,4,5] [] [] t8453 = true := by
  decide +kernel
def t8452 : CertTree := (.conflictDup 1 3 8 10)
theorem t8452_ok : checkTreeNode 11 72 7 [1,6,3,0,2,0,0,0,4,5] [] [] t8452 = true := by
  decide +kernel
def t8451 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t8451_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,0,0,4,5] [6] [] t8451 = true := by
  decide +kernel
def t8450 : CertTree := (.branch false t22213 [(1,t22214),(3,t22215),(5,t22216),(6,t22217)])
theorem t8450_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,0,5,4,6] [] [] t8450 = true := by
  dsimp only [t8450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22213_ok,t22214_ok,t22215_ok,t22216_ok,t22217_ok]
  decide +kernel
def t8449 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t8449_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,6,5,4,0] [] [] t8449 = true := by
  decide +kernel
def t8448 : CertTree := (.branch false t22208 [(1,t22209),(3,t22210),(6,t22211),(9,t22212)])
theorem t8448_ok : checkTreeNode 11 72 7 [1,0,3,0,2,6,0,5,4,0] [] [] t8448 = true := by
  dsimp only [t8448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22208_ok,t22209_ok,t22210_ok,t22211_ok,t22212_ok]
  decide +kernel
def t8447 : CertTree := (.conflictDup 2 4 7 9)
theorem t8447_ok : checkTreeNode 11 72 7 [1,0,3,6,2,0,0,5,4,0] [] [] t8447 = true := by
  decide +kernel
def t8446 : CertTree := (.conflictDup 1 3 7 9)
theorem t8446_ok : checkTreeNode 11 72 7 [1,6,3,0,2,0,0,5,4,0] [] [] t8446 = true := by
  decide +kernel
def t8445 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t8445_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,0,5,4,0] [6] [] t8445 = true := by
  decide +kernel
def t8444 : CertTree := (.branch false t22203 [(1,t22204),(3,t22205),(5,t22206),(7,t22207)])
theorem t8444_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,5,0,4,6] [] [] t8444 = true := by
  dsimp only [t8444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22203_ok,t22204_ok,t22205_ok,t22206_ok,t22207_ok]
  decide +kernel
def t8443 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t8443_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,5,6,4,0] [] [] t8443 = true := by
  decide +kernel
def t8442 : CertTree := (.dual 10000 [(833,p 0x1529492a520e290612828f1c83162882),(834,p 0x2a529221080e1882)] [])
theorem t8442_ok : checkTreeNode 11 72 7 [1,0,3,0,2,6,5,0,4,0] [] [] t8442 = true := by
  decide +kernel
def t8441 : CertTree := (.dual 9998 [(690,p 0x1529492a520e4c8314418818c3162882),(344,p 0xa94a495290722398a1cc4162882),(690,p 0x529421080a1082),(173,p 0x294a0a1082)] [])
theorem t8441_ok : checkTreeNode 11 72 7 [1,0,3,6,2,0,5,0,4,0] [] [] t8441 = true := by
  decide +kernel
def t8440 : CertTree := (.advance 0 2 t22202)
theorem t8440_ok : checkTreeNode 11 72 7 [1,6,3,0,2,0,5,0,4,0] [] [] t8440 = true := by
  dsimp only [t8440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22202_ok]
  decide +kernel
def t8439 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t8439_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,5,0,4,0] [6] [] t8439 = true := by
  decide +kernel
def t8438 : CertTree := (.advance 4 6 t22201)
theorem t8438_ok : checkTreeNode 11 72 7 [1,0,3,0,2,5,0,0,4,6] [] [] t8438 = true := by
  dsimp only [t8438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22201_ok]
  decide +kernel
def t8437 : CertTree := (.advance 4 6 t22200)
theorem t8437_ok : checkTreeNode 11 72 7 [1,0,3,0,2,5,0,6,4,0] [] [] t8437 = true := by
  dsimp only [t8437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22200_ok]
  decide +kernel
def t8436 : CertTree := (.dual 10000 [(833,p 0x1529492a520e290612828f1c83162882),(834,p 0x2a529221080e1882)] [])
theorem t8436_ok : checkTreeNode 11 72 7 [1,0,3,0,2,5,6,0,4,0] [] [] t8436 = true := by
  decide +kernel
def t8435 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t8435_ok : checkTreeNode 11 72 7 [1,0,3,6,2,5,0,0,4,0] [] [] t8435 = true := by
  decide +kernel
def t8434 : CertTree := (.conflictDup 0 2 4 6)
theorem t8434_ok : checkTreeNode 11 72 7 [1,6,3,0,2,5,0,0,4,0] [] [] t8434 = true := by
  decide +kernel
def t8433 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t8433_ok : checkTreeNode 11 72 7 [1,0,3,0,2,5,0,0,4,0] [6] [] t8433 = true := by
  decide +kernel
def t8432 : CertTree := (.branch false t22195 [(1,t22196),(3,t22197),(5,t22198),(6,t22199)])
theorem t8432_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,0,4,6,5] [] [] t8432 = true := by
  dsimp only [t8432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22195_ok,t22196_ok,t22197_ok,t22198_ok,t22199_ok]
  decide +kernel
def t8431 : CertTree := (.branch false t22190 [(1,t22191),(3,t22192),(5,t22193),(8,t22194)])
theorem t8431_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,6,4,0,5] [] [] t8431 = true := by
  dsimp only [t8431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22190_ok,t22191_ok,t22192_ok,t22193_ok,t22194_ok]
  decide +kernel
def t8430 : CertTree := (.branch false t22185 [(1,t22186),(3,t22187),(6,t22188),(8,t22189)])
theorem t8430_ok : checkTreeNode 11 72 7 [1,0,3,0,2,6,0,4,0,5] [] [] t8430 = true := by
  dsimp only [t8430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22185_ok,t22186_ok,t22187_ok,t22188_ok,t22189_ok]
  decide +kernel
def t8429 : CertTree := (.dual 8 [(1,p 0xa949415447314398818c3162882),(2,p 0x4a52)] [])
theorem t8429_ok : checkTreeNode 11 72 7 [1,0,3,6,2,0,0,4,0,5] [] [] t8429 = true := by
  decide +kernel
def t8428 : CertTree := (.advance 0 2 t22184)
theorem t8428_ok : checkTreeNode 11 72 7 [1,6,3,0,2,0,0,4,0,5] [] [] t8428 = true := by
  dsimp only [t8428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22184_ok]
  decide +kernel
def t8427 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t8427_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,0,4,0,5] [6] [] t8427 = true := by
  decide +kernel
def t8426 : CertTree := (.branch false t22179 [(1,t22180),(3,t22181),(5,t22182),(6,t22183)])
theorem t8426_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,0,4,5,6] [] [] t8426 = true := by
  dsimp only [t8426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22179_ok,t22180_ok,t22181_ok,t22182_ok,t22183_ok]
  decide +kernel
def t8425 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t8425_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,6,4,5,0] [] [] t8425 = true := by
  decide +kernel
def t8424 : CertTree := (.branch false t22174 [(1,t22175),(3,t22176),(6,t22177),(9,t22178)])
theorem t8424_ok : checkTreeNode 11 72 7 [1,0,3,0,2,6,0,4,5,0] [] [] t8424 = true := by
  dsimp only [t8424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22174_ok,t22175_ok,t22176_ok,t22177_ok,t22178_ok]
  decide +kernel
def t8423 : CertTree := (.conflictDup 2 4 7 9)
theorem t8423_ok : checkTreeNode 11 72 7 [1,0,3,6,2,0,0,4,5,0] [] [] t8423 = true := by
  decide +kernel
def t8422 : CertTree := (.conflictDup 1 3 7 9)
theorem t8422_ok : checkTreeNode 11 72 7 [1,6,3,0,2,0,0,4,5,0] [] [] t8422 = true := by
  decide +kernel
def t8421 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t8421_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,0,4,5,0] [6] [] t8421 = true := by
  decide +kernel
def t8420 : CertTree := (.advance 4 6 t22173)
theorem t8420_ok : checkTreeNode 11 72 7 [1,0,3,0,2,5,0,4,0,6] [] [] t8420 = true := by
  dsimp only [t8420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22173_ok]
  decide +kernel
def t8419 : CertTree := (.dual 10002 [(455,p 0x15294914a41528e612728d18831a3082),(454,p 0x15294914a41524e612728d1883162882),(455,p 0x2a52921ce70e1882),(5000,p 0x5294)] [])
theorem t8419_ok : checkTreeNode 11 72 7 [1,0,3,0,2,5,0,4,6,0] [] [] t8419 = true := by
  decide +kernel
def t8418 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f1883162882),(2,p 0x555292814938d1483122082),(2,p 0xaaa525014840e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t8418_ok : checkTreeNode 11 72 7 [1,0,3,0,2,5,6,4,0,0] [] [] t8418 = true := by
  decide +kernel
def t8417 : CertTree := (.dual 30 [(1,p 0xaaa525054a39841ca1ce4162882),(2,p 0x55529282a41cc1ce5122082),(2,p 0x2aa94940f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t8417_ok : checkTreeNode 11 72 7 [1,0,3,6,2,5,0,4,0,0] [] [] t8417 = true := by
  decide +kernel
def t8416 : CertTree := (.conflictDup 0 2 4 6)
theorem t8416_ok : checkTreeNode 11 72 7 [1,6,3,0,2,5,0,4,0,0] [] [] t8416 = true := by
  decide +kernel
def t8415 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t8415_ok : checkTreeNode 11 72 7 [1,0,3,0,2,5,0,4,0,0] [6] [] t8415 = true := by
  decide +kernel
def t2504 : CertTree := (.branch false t8451 [(1,t8452),(3,t8453),(5,t8454),(6,t8455),(7,t8456)])
theorem t2504_ok : checkTreeNode 11 72 6 [1,0,3,0,2,0,0,0,4,5] [] [] t2504 = true := by
  dsimp only [t2504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8451_ok,t8452_ok,t8453_ok,t8454_ok,t8455_ok,t8456_ok]
  decide +kernel
def t2503 : CertTree := (.branch false t8445 [(1,t8446),(3,t8447),(5,t8448),(6,t8449),(9,t8450)])
theorem t2503_ok : checkTreeNode 11 72 6 [1,0,3,0,2,0,0,5,4,0] [] [] t2503 = true := by
  dsimp only [t2503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8445_ok,t8446_ok,t8447_ok,t8448_ok,t8449_ok,t8450_ok]
  decide +kernel
def t2502 : CertTree := (.branch false t8439 [(1,t8440),(3,t8441),(5,t8442),(7,t8443),(9,t8444)])
theorem t2502_ok : checkTreeNode 11 72 6 [1,0,3,0,2,0,5,0,4,0] [] [] t2502 = true := by
  dsimp only [t2502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8439_ok,t8440_ok,t8441_ok,t8442_ok,t8443_ok,t8444_ok]
  decide +kernel
def t2501 : CertTree := (.branch false t8433 [(1,t8434),(3,t8435),(6,t8436),(7,t8437),(9,t8438)])
theorem t2501_ok : checkTreeNode 11 72 6 [1,0,3,0,2,5,0,0,4,0] [] [] t2501 = true := by
  dsimp only [t2501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8433_ok,t8434_ok,t8435_ok,t8436_ok,t8437_ok,t8438_ok]
  decide +kernel
def t2500 : CertTree := (.dual 5000 [(156,p 0x2a5292555548314398818c3162882),(469,p 0x2a52925553c7314398818c3162882)] [])
theorem t2500_ok : checkTreeNode 11 72 6 [1,0,3,5,2,0,0,0,4,0] [] [] t2500 = true := by
  decide +kernel
def t2499 : CertTree := (.dual 10002 [(1071,p 0x2a52925533c731458a41852082902),(358,p 0xa94a4954cf1cc5162906),(2142,p 0x1529492279a318a),(715,p 0x1529492239ce)] [])
theorem t2499_ok : checkTreeNode 11 72 6 [1,5,3,0,2,0,0,0,4,0] [] [] t2499 = true := by
  decide +kernel
def t2498 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f1883162882),(2,p 0x54a524aaa88e628d1483122082),(2,p 0x1529492a79e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t2498_ok : checkTreeNode 11 72 6 [1,0,3,0,2,0,0,0,4,0] [5] [] t2498 = true := by
  decide +kernel
def t2497 : CertTree := (.branch false t8427 [(1,t8428),(3,t8429),(5,t8430),(6,t8431),(8,t8432)])
theorem t2497_ok : checkTreeNode 11 72 6 [1,0,3,0,2,0,0,4,0,5] [] [] t2497 = true := by
  dsimp only [t2497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8427_ok,t8428_ok,t8429_ok,t8430_ok,t8431_ok,t8432_ok]
  decide +kernel
def t2496 : CertTree := (.branch false t8421 [(1,t8422),(3,t8423),(5,t8424),(6,t8425),(9,t8426)])
theorem t2496_ok : checkTreeNode 11 72 6 [1,0,3,0,2,0,0,4,5,0] [] [] t2496 = true := by
  dsimp only [t2496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8421_ok,t8422_ok,t8423_ok,t8424_ok,t8425_ok,t8426_ok]
  decide +kernel
def t2495 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c890628b1483162882),(834,p 0x2aa94940a49c890628b14830e1882)] [])
theorem t2495_ok : checkTreeNode 11 72 6 [1,0,3,0,2,0,5,4,0,0] [] [] t2495 = true := by
  decide +kernel
def t2494 : CertTree := (.branch false t8415 [(1,t8416),(3,t8417),(6,t8418),(8,t8419),(9,t8420)])
theorem t2494_ok : checkTreeNode 11 72 6 [1,0,3,0,2,5,0,4,0,0] [] [] t2494 = true := by
  dsimp only [t2494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8415_ok,t8416_ok,t8417_ok,t8418_ok,t8419_ok,t8420_ok]
  decide +kernel
def t2493 : CertTree := (.dual 10002 [(870,p 0x2aa9494154c8314418818c3162882),(144,p 0x1554a4a099a318a18c4162882),(943,p 0x55325280a1082),(1304,p 0x2a4a52),(3840,p 0x5294)] [])
theorem t2493_ok : checkTreeNode 11 72 6 [1,0,3,5,2,0,0,4,0,0] [] [] t2493 = true := by
  decide +kernel
def t2492 : CertTree := (.dual 10 [(1,p 0x2aa94941544831468c41852082902),(1,p 0x154c94a089a318a),(2,p 0x2a4a52),(3,p 0x5294)] [])
theorem t2492_ok : checkTreeNode 11 72 6 [1,5,3,0,2,0,0,4,0,0] [] [] t2492 = true := by
  decide +kernel
def t2491 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f1883162882),(2,p 0x55529282a88e628d1483122082),(2,p 0x1554a4a079e318a14840e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t2491_ok : checkTreeNode 11 72 6 [1,0,3,0,2,0,0,4,0,0] [5] [] t2491 = true := by
  decide +kernel
def t512 : CertTree := (.branch false t2498 [(1,t2499),(3,t2500),(5,t2501),(6,t2502),(7,t2503),(9,t2504)])
theorem t512_ok : checkTreeNode 11 72 5 [1,0,3,0,2,0,0,0,4,0] [] [] t512 = true := by
  dsimp only [t512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2498_ok,t2499_ok,t2500_ok,t2501_ok,t2502_ok,t2503_ok,t2504_ok]
  decide +kernel
def t511 : CertTree := (.branch false t2491 [(1,t2492),(3,t2493),(5,t2494),(6,t2495),(8,t2496),(9,t2497)])
theorem t511_ok : checkTreeNode 11 72 5 [1,0,3,0,2,0,0,4,0,0] [] [] t511 = true := by
  dsimp only [t511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2491_ok,t2492_ok,t2493_ok,t2494_ok,t2495_ok,t2496_ok,t2497_ok]
  decide +kernel
end Pure11L72
