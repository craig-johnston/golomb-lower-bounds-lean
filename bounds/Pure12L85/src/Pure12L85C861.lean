import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209898 : CertTree := (.conflictDup 2 5 7 10)
theorem t209898_ok : checkTreeNode 12 85 16 [1,0,8,6,11,9,4,15,7,3,2] [] [] t209898 = true := by
  decide +kernel
def t209897 : CertTree := (.conflictDup 0 3 4 7)
theorem t209897_ok : checkTreeNode 12 85 16 [1,15,8,6,11,9,4,0,7,3,2] [] [] t209897 = true := by
  decide +kernel
def t209896 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t209896_ok : checkTreeNode 12 85 16 [1,0,8,6,11,9,4,0,7,3,2] [15] [] t209896 = true := by
  decide +kernel
def t209895 : CertTree := (.conflictDup 1 4 7 11)
theorem t209895_ok : checkTreeNode 12 85 16 [1,8,13,6,11,14,4,15,7,3,2] [] [] t209895 = true := by
  decide +kernel
def t209894 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t209894_ok : checkTreeNode 12 85 16 [1,8,13,6,11,14,4,0,7,3,2] [15] [] t209894 = true := by
  decide +kernel
def t206901 : CertTree := (.branch false t209896 [(1,t209897),(7,t209898)])
theorem t206901_ok : checkTreeNode 12 85 15 [1,0,8,6,11,9,4,0,7,3,2] [] [] t206901 = true := by
  dsimp only [t206901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209896_ok,t209897_ok,t209898_ok]
  decide +kernel
def t206900 : CertTree := (.conflictDup 1 3 7 9)
theorem t206900_ok : checkTreeNode 12 85 15 [1,8,13,6,11,0,4,14,7,3,2] [] [] t206900 = true := by
  decide +kernel
def t206899 : CertTree := (.branch false t209894 [(7,t209895)])
theorem t206899_ok : checkTreeNode 12 85 15 [1,8,13,6,11,14,4,0,7,3,2] [] [] t206899 = true := by
  dsimp only [t206899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209894_ok,t209895_ok]
  decide +kernel
def t206898 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206898_ok : checkTreeNode 12 85 15 [1,8,13,6,11,0,4,0,7,3,2] [14] [] t206898 = true := by
  decide +kernel
def t198132 : CertTree := (.conflictDup 4 7 7 10)
theorem t198132_ok : checkTreeNode 12 85 14 [1,7,0,10,6,13,4,11,9,3,2] [] [] t198132 = true := by
  decide +kernel
def t198131 : CertTree := (.conflictDup 2 4 7 10)
theorem t198131_ok : checkTreeNode 12 85 14 [1,7,13,10,6,0,4,11,9,3,2] [] [] t198131 = true := by
  decide +kernel
def t198130 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198130_ok : checkTreeNode 12 85 14 [1,7,0,10,6,0,4,11,9,3,2] [13] [] t198130 = true := by
  decide +kernel
def t198129 : CertTree := (.conflictDup 3 6 7 11)
theorem t198129_ok : checkTreeNode 12 85 14 [1,7,0,10,6,11,4,13,9,3,2] [] [] t198129 = true := by
  decide +kernel
def t198128 : CertTree := (.conflictDup 0 3 4 7)
theorem t198128_ok : checkTreeNode 12 85 14 [1,7,13,10,6,11,4,0,9,3,2] [] [] t198128 = true := by
  decide +kernel
def t198127 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198127_ok : checkTreeNode 12 85 14 [1,7,0,10,6,11,4,0,9,3,2] [13] [] t198127 = true := by
  decide +kernel
def t198126 : CertTree := (.conflictDup 2 5 7 11)
theorem t198126_ok : checkTreeNode 12 85 14 [1,7,11,10,6,0,4,13,9,3,2] [] [] t198126 = true := by
  decide +kernel
def t198125 : CertTree := (.conflictDup 0 3 4 6)
theorem t198125_ok : checkTreeNode 12 85 14 [1,7,11,10,6,13,4,0,9,3,2] [] [] t198125 = true := by
  decide +kernel
def t198124 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t198124_ok : checkTreeNode 12 85 14 [1,7,11,10,6,0,4,0,9,3,2] [13] [] t198124 = true := by
  decide +kernel
def t198123 : CertTree := (.conflictDup 4 7 7 10)
theorem t198123_ok : checkTreeNode 12 85 14 [1,7,10,0,6,13,4,11,9,3,2] [] [] t198123 = true := by
  decide +kernel
def t198122 : CertTree := (.conflictDup 2 4 7 10)
theorem t198122_ok : checkTreeNode 12 85 14 [1,7,10,13,6,0,4,11,9,3,2] [] [] t198122 = true := by
  decide +kernel
def t198121 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t198121_ok : checkTreeNode 12 85 14 [1,7,10,0,6,0,4,11,9,3,2] [13] [] t198121 = true := by
  decide +kernel
def t198120 : CertTree := (.advance 2 4 t206901)
theorem t198120_ok : checkTreeNode 12 85 14 [1,0,8,6,11,9,4,0,7,3,2] [] [] t198120 = true := by
  dsimp only [t198120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206901_ok]
  decide +kernel
def t198119 : CertTree := (.conflictDup 3 5 6 8)
theorem t198119_ok : checkTreeNode 12 85 14 [1,8,0,6,11,0,4,13,7,3,2] [] [] t198119 = true := by
  decide +kernel
def t198118 : CertTree := (.conflictDup 3 5 5 7)
theorem t198118_ok : checkTreeNode 12 85 14 [1,8,0,6,11,13,4,0,7,3,2] [] [] t198118 = true := by
  decide +kernel
def t198117 : CertTree := (.branch false t206898 [(5,t206899),(7,t206900)])
theorem t198117_ok : checkTreeNode 12 85 14 [1,8,13,6,11,0,4,0,7,3,2] [] [] t198117 = true := by
  dsimp only [t198117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206898_ok,t206899_ok,t206900_ok]
  decide +kernel
def t198116 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t198116_ok : checkTreeNode 12 85 14 [1,8,0,6,11,0,4,0,7,3,2] [13] [] t198116 = true := by
  decide +kernel
def t198115 : CertTree := (.conflictDup 1 4 7 11)
theorem t198115_ok : checkTreeNode 12 85 14 [1,8,11,6,0,0,4,13,7,3,2] [] [] t198115 = true := by
  decide +kernel
def t198114 : CertTree := (.conflictDup 2 4 5 7)
theorem t198114_ok : checkTreeNode 12 85 14 [1,8,11,6,0,13,4,0,7,3,2] [] [] t198114 = true := by
  decide +kernel
def t198113 : CertTree := (.conflictDup 1 3 3 5)
theorem t198113_ok : checkTreeNode 12 85 14 [1,8,11,6,13,0,4,0,7,3,2] [] [] t198113 = true := by
  decide +kernel
def t198112 : CertTree := (.dual 48 [(2,p 0x2e5a0e4d11ca40c51852882942),(1,p 0xb9283913c62902946),(2,p 0x5c841c89e3148),(3,p 0x44841c79a2948),(1,p 0x21081a294a)] [])
theorem t198112_ok : checkTreeNode 12 85 14 [1,8,11,6,0,0,4,0,7,3,2] [13] [] t198112 = true := by
  decide +kernel
def t198111 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t198111_ok : checkTreeNode 12 85 14 [1,9,0,6,0,8,4,7,13,3,2] [] [] t198111 = true := by
  decide +kernel
def t198110 : CertTree := (.conflictDup 3 5 5 8)
theorem t198110_ok : checkTreeNode 12 85 14 [1,9,0,6,13,8,4,7,0,3,2] [] [] t198110 = true := by
  decide +kernel
def t198109 : CertTree := (.conflictDup 2 4 5 8)
theorem t198109_ok : checkTreeNode 12 85 14 [1,9,13,6,0,8,4,7,0,3,2] [] [] t198109 = true := by
  decide +kernel
def t198108 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t198108_ok : checkTreeNode 12 85 14 [1,9,0,6,0,8,4,7,0,3,2] [13] [] t198108 = true := by
  decide +kernel
def t198107 : CertTree := (.conflictDup 5 7 8 10)
theorem t198107_ok : checkTreeNode 12 85 14 [1,9,0,6,8,12,4,7,13,3,2] [] [] t198107 = true := by
  decide +kernel
def t198106 : CertTree := (.conflictDup 0 3 5 8)
theorem t198106_ok : checkTreeNode 12 85 14 [1,9,13,6,8,12,4,7,0,3,2] [] [] t198106 = true := by
  decide +kernel
def t198105 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198105_ok : checkTreeNode 12 85 14 [1,9,0,6,8,12,4,7,0,3,2] [13] [] t198105 = true := by
  decide +kernel
def t198104 : CertTree := (.conflictDup 2 4 8 11)
theorem t198104_ok : checkTreeNode 12 85 14 [1,9,12,6,8,0,4,7,13,3,2] [] [] t198104 = true := by
  decide +kernel
def t198103 : CertTree := (.conflictDup 1 3 4 6)
theorem t198103_ok : checkTreeNode 12 85 14 [1,9,12,6,8,13,4,7,0,3,2] [] [] t198103 = true := by
  decide +kernel
def t198102 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198102_ok : checkTreeNode 12 85 14 [1,9,12,6,8,0,4,7,0,3,2] [13] [] t198102 = true := by
  decide +kernel
def t198101 : CertTree := (.conflictDup 3 5 8 11)
theorem t198101_ok : checkTreeNode 12 85 14 [1,8,0,6,12,10,4,7,13,3,2] [] [] t198101 = true := by
  decide +kernel
def t198100 : CertTree := (.conflictDup 1 3 5 8)
theorem t198100_ok : checkTreeNode 12 85 14 [1,8,13,6,12,10,4,7,0,3,2] [] [] t198100 = true := by
  decide +kernel
def t198099 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198099_ok : checkTreeNode 12 85 14 [1,8,0,6,12,10,4,7,0,3,2] [13] [] t198099 = true := by
  decide +kernel
def t198098 : CertTree := (.conflictDup 2 4 8 11)
theorem t198098_ok : checkTreeNode 12 85 14 [1,8,12,6,10,0,4,7,13,3,2] [] [] t198098 = true := by
  decide +kernel
def t198097 : CertTree := (.conflictDup 0 4 4 7)
theorem t198097_ok : checkTreeNode 12 85 14 [1,8,12,6,10,13,4,7,0,3,2] [] [] t198097 = true := by
  decide +kernel
def t198096 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198096_ok : checkTreeNode 12 85 14 [1,8,12,6,10,0,4,7,0,3,2] [13] [] t198096 = true := by
  decide +kernel
def t178790 : CertTree := (.branch false t198130 [(2,t198131),(5,t198132)])
theorem t178790_ok : checkTreeNode 12 85 13 [1,7,0,10,6,0,4,11,9,3,2] [] [] t178790 = true := by
  dsimp only [t178790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198130_ok,t198131_ok,t198132_ok]
  decide +kernel
def t178789 : CertTree := (.branch false t198127 [(2,t198128),(7,t198129)])
theorem t178789_ok : checkTreeNode 12 85 13 [1,7,0,10,6,11,4,0,9,3,2] [] [] t178789 = true := by
  dsimp only [t178789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198127_ok,t198128_ok,t198129_ok]
  decide +kernel
def t178788 : CertTree := (.branch false t198124 [(5,t198125),(7,t198126)])
theorem t178788_ok : checkTreeNode 12 85 13 [1,7,11,10,6,0,4,0,9,3,2] [] [] t178788 = true := by
  dsimp only [t178788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198124_ok,t198125_ok,t198126_ok]
  decide +kernel
def t178787 : CertTree := (.branch false t198121 [(3,t198122),(5,t198123)])
theorem t178787_ok : checkTreeNode 12 85 13 [1,7,10,0,6,0,4,11,9,3,2] [] [] t178787 = true := by
  dsimp only [t178787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198121_ok,t198122_ok,t198123_ok]
  decide +kernel
def t178786 : CertTree := (.conflictDup 3 5 8 11)
theorem t178786_ok : checkTreeNode 12 85 13 [1,7,0,11,6,10,4,9,12,3,2] [] [] t178786 = true := by
  decide +kernel
def t178785 : CertTree := (.conflictDup 2 4 5 8)
theorem t178785_ok : checkTreeNode 12 85 13 [1,7,12,11,6,10,4,9,0,3,2] [] [] t178785 = true := by
  decide +kernel
def t178784 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178784_ok : checkTreeNode 12 85 13 [1,7,0,11,6,10,4,9,0,3,2] [12] [] t178784 = true := by
  decide +kernel
def t178783 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t178783_ok : checkTreeNode 12 85 13 [1,7,11,0,6,10,4,9,12,3,2] [] [] t178783 = true := by
  decide +kernel
def t178782 : CertTree := (.conflictDup 2 4 5 8)
theorem t178782_ok : checkTreeNode 12 85 13 [1,7,11,12,6,10,4,9,0,3,2] [] [] t178782 = true := by
  decide +kernel
def t178781 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t178781_ok : checkTreeNode 12 85 13 [1,7,11,0,6,10,4,9,0,3,2] [12] [] t178781 = true := by
  decide +kernel
def t178780 : CertTree := (.conflictDup 4 6 8 11)
theorem t178780_ok : checkTreeNode 12 85 13 [1,7,0,10,6,11,4,9,12,3,2] [] [] t178780 = true := by
  decide +kernel
def t178779 : CertTree := (.conflictDup 0 4 4 8)
theorem t178779_ok : checkTreeNode 12 85 13 [1,7,12,10,6,11,4,9,0,3,2] [] [] t178779 = true := by
  decide +kernel
def t178778 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178778_ok : checkTreeNode 12 85 13 [1,7,0,10,6,11,4,9,0,3,2] [12] [] t178778 = true := by
  decide +kernel
def t178777 : CertTree := (.conflictDup 2 4 7 9)
theorem t178777_ok : checkTreeNode 12 85 13 [1,7,11,10,6,0,4,9,12,3,2] [] [] t178777 = true := by
  decide +kernel
def t178776 : CertTree := (.conflictDup 3 5 5 7)
theorem t178776_ok : checkTreeNode 12 85 13 [1,7,11,10,6,12,4,9,0,3,2] [] [] t178776 = true := by
  decide +kernel
def t178775 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t178775_ok : checkTreeNode 12 85 13 [1,7,11,10,6,0,4,9,0,3,2] [12] [] t178775 = true := by
  decide +kernel
def t178774 : CertTree := (.conflictDup 5 7 8 11)
theorem t178774_ok : checkTreeNode 12 85 13 [1,7,10,0,6,12,4,9,11,3,2] [] [] t178774 = true := by
  decide +kernel
def t178773 : CertTree := (.conflictDup 1 4 6 11)
theorem t178773_ok : checkTreeNode 12 85 13 [1,7,10,12,6,0,4,9,11,3,2] [] [] t178773 = true := by
  decide +kernel
def t178772 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t178772_ok : checkTreeNode 12 85 13 [1,7,10,0,6,0,4,9,11,3,2] [12] [] t178772 = true := by
  decide +kernel
def t178771 : CertTree := (.conflictDup 3 5 8 11)
theorem t178771_ok : checkTreeNode 12 85 13 [1,7,0,11,6,9,4,10,12,3,2] [] [] t178771 = true := by
  decide +kernel
def t178770 : CertTree := (.conflictDup 2 4 5 8)
theorem t178770_ok : checkTreeNode 12 85 13 [1,7,12,11,6,9,4,10,0,3,2] [] [] t178770 = true := by
  decide +kernel
def t178769 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178769_ok : checkTreeNode 12 85 13 [1,7,0,11,6,9,4,10,0,3,2] [12] [] t178769 = true := by
  decide +kernel
def t178768 : CertTree := (.conflictDup 3 5 8 10)
theorem t178768_ok : checkTreeNode 12 85 13 [1,7,11,9,6,0,4,10,12,3,2] [] [] t178768 = true := by
  decide +kernel
def t178767 : CertTree := (.conflictDup 2 5 5 8)
theorem t178767_ok : checkTreeNode 12 85 13 [1,7,11,9,6,12,4,10,0,3,2] [] [] t178767 = true := by
  decide +kernel
def t178766 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t178766_ok : checkTreeNode 12 85 13 [1,7,11,9,6,0,4,10,0,3,2] [12] [] t178766 = true := by
  decide +kernel
def t178765 : CertTree := (.conflictDup 6 8 8 11)
theorem t178765_ok : checkTreeNode 12 85 13 [1,7,10,9,6,0,4,12,11,3,2] [] [] t178765 = true := by
  decide +kernel
def t178764 : CertTree := (.conflictDup 5 7 8 11)
theorem t178764_ok : checkTreeNode 12 85 13 [1,7,10,9,6,12,4,0,11,3,2] [] [] t178764 = true := by
  decide +kernel
def t178763 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t178763_ok : checkTreeNode 12 85 13 [1,7,10,9,6,0,4,0,11,3,2] [12] [] t178763 = true := by
  decide +kernel
def t178762 : CertTree := (.advance 5 7 t198120)
theorem t178762_ok : checkTreeNode 12 85 13 [1,0,8,6,11,9,4,0,7,3,2] [] [] t178762 = true := by
  dsimp only [t178762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198120_ok]
  decide +kernel
def t178761 : CertTree := (.branch false t198116 [(2,t198117),(5,t198118),(7,t198119)])
theorem t178761_ok : checkTreeNode 12 85 13 [1,8,0,6,11,0,4,0,7,3,2] [] [] t178761 = true := by
  dsimp only [t178761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198116_ok,t198117_ok,t198118_ok,t198119_ok]
  decide +kernel
def t178760 : CertTree := (.branch false t198112 [(4,t198113),(5,t198114),(7,t198115)])
theorem t178760_ok : checkTreeNode 12 85 13 [1,8,11,6,0,0,4,0,7,3,2] [] [] t178760 = true := by
  dsimp only [t178760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198112_ok,t198113_ok,t198114_ok,t198115_ok]
  decide +kernel
def t178759 : CertTree := (.branch false t198108 [(2,t198109),(4,t198110),(8,t198111)])
theorem t178759_ok : checkTreeNode 12 85 13 [1,9,0,6,0,8,4,7,0,3,2] [] [] t178759 = true := by
  dsimp only [t178759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198108_ok,t198109_ok,t198110_ok,t198111_ok]
  decide +kernel
def t178758 : CertTree := (.dual 10003 [(476,p 0x4c831439882c418820c2),(953,p 0x44731431882c418820c2)] [])
theorem t178758_ok : checkTreeNode 12 85 13 [1,9,0,6,8,0,4,7,12,3,2] [] [] t178758 = true := by
  decide +kernel
def t178757 : CertTree := (.branch false t198105 [(2,t198106),(8,t198107)])
theorem t178757_ok : checkTreeNode 12 85 13 [1,9,0,6,8,12,4,7,0,3,2] [] [] t178757 = true := by
  dsimp only [t178757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198105_ok,t198106_ok,t198107_ok]
  decide +kernel
def t178756 : CertTree := (.branch false t198102 [(5,t198103),(8,t198104)])
theorem t178756_ok : checkTreeNode 12 85 13 [1,9,12,6,8,0,4,7,0,3,2] [] [] t178756 = true := by
  dsimp only [t178756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198102_ok,t198103_ok,t198104_ok]
  decide +kernel
def t178755 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t178755_ok : checkTreeNode 12 85 13 [1,9,0,6,8,0,4,7,0,3,2] [12] [] t178755 = true := by
  decide +kernel
def t178754 : CertTree := (.conflictDup 1 3 8 11)
theorem t178754_ok : checkTreeNode 12 85 13 [1,9,8,6,0,0,4,7,12,3,2] [] [] t178754 = true := by
  decide +kernel
def t178753 : CertTree := (.conflictDup 1 4 5 8)
theorem t178753_ok : checkTreeNode 12 85 13 [1,9,8,6,0,12,4,7,0,3,2] [] [] t178753 = true := by
  decide +kernel
def t178752 : CertTree := (.conflictDup 0 3 3 5)
theorem t178752_ok : checkTreeNode 12 85 13 [1,9,8,6,12,0,4,7,0,3,2] [] [] t178752 = true := by
  decide +kernel
def t178751 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t178751_ok : checkTreeNode 12 85 13 [1,9,8,6,0,0,4,7,0,3,2] [12] [] t178751 = true := by
  decide +kernel
def t178750 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t178750_ok : checkTreeNode 12 85 13 [1,8,0,6,0,10,4,7,12,3,2] [] [] t178750 = true := by
  decide +kernel
def t178749 : CertTree := (.branch false t198099 [(2,t198100),(8,t198101)])
theorem t178749_ok : checkTreeNode 12 85 13 [1,8,0,6,12,10,4,7,0,3,2] [] [] t178749 = true := by
  dsimp only [t178749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198099_ok,t198100_ok,t198101_ok]
  decide +kernel
def t178748 : CertTree := (.conflictDup 0 3 5 8)
theorem t178748_ok : checkTreeNode 12 85 13 [1,8,12,6,0,10,4,7,0,3,2] [] [] t178748 = true := by
  decide +kernel
def t178747 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t178747_ok : checkTreeNode 12 85 13 [1,8,0,6,0,10,4,7,0,3,2] [12] [] t178747 = true := by
  decide +kernel
def t178746 : CertTree := (.dual 10003 [(476,p 0x4c831439882c418820c2),(953,p 0x44731431882c418820c2)] [])
theorem t178746_ok : checkTreeNode 12 85 13 [1,8,0,6,10,0,4,7,12,3,2] [] [] t178746 = true := by
  decide +kernel
def t178745 : CertTree := (.conflictDup 3 5 5 7)
theorem t178745_ok : checkTreeNode 12 85 13 [1,8,0,6,10,12,4,7,0,3,2] [] [] t178745 = true := by
  decide +kernel
def t178744 : CertTree := (.branch false t198096 [(5,t198097),(8,t198098)])
theorem t178744_ok : checkTreeNode 12 85 13 [1,8,12,6,10,0,4,7,0,3,2] [] [] t178744 = true := by
  dsimp only [t178744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198096_ok,t198097_ok,t198098_ok]
  decide +kernel
def t178743 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t178743_ok : checkTreeNode 12 85 13 [1,8,0,6,10,0,4,7,0,3,2] [12] [] t178743 = true := by
  decide +kernel
def t178742 : CertTree := (.conflictDup 1 4 7 11)
theorem t178742_ok : checkTreeNode 12 85 13 [1,8,10,6,0,0,4,7,12,3,2] [] [] t178742 = true := by
  decide +kernel
def t178741 : CertTree := (.conflictDup 2 4 5 7)
theorem t178741_ok : checkTreeNode 12 85 13 [1,8,10,6,0,12,4,7,0,3,2] [] [] t178741 = true := by
  decide +kernel
def t178740 : CertTree := (.conflictDup 1 3 3 5)
theorem t178740_ok : checkTreeNode 12 85 13 [1,8,10,6,12,0,4,7,0,3,2] [] [] t178740 = true := by
  decide +kernel
def t178739 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t178739_ok : checkTreeNode 12 85 13 [1,8,10,6,0,0,4,7,0,3,2] [12] [] t178739 = true := by
  decide +kernel
def t146229 : CertTree := (.advance 8 10 t178790)
theorem t146229_ok : checkTreeNode 12 85 12 [1,7,0,10,6,0,4,11,9,3,2] [] [] t146229 = true := by
  dsimp only [t146229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178790_ok]
  decide +kernel
def t146228 : CertTree := (.advance 8 10 t178789)
theorem t146228_ok : checkTreeNode 12 85 12 [1,7,0,10,6,11,4,0,9,3,2] [] [] t146228 = true := by
  dsimp only [t146228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178789_ok]
  decide +kernel
def t146227 : CertTree := (.advance 8 10 t178788)
theorem t146227_ok : checkTreeNode 12 85 12 [1,7,11,10,6,0,4,0,9,3,2] [] [] t146227 = true := by
  dsimp only [t146227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178788_ok]
  decide +kernel
def t146226 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t146226_ok : checkTreeNode 12 85 12 [1,7,0,10,6,0,4,0,9,3,2] [11] [] t146226 = true := by
  decide +kernel
def t146225 : CertTree := (.advance 8 10 t178787)
theorem t146225_ok : checkTreeNode 12 85 12 [1,7,10,0,6,0,4,11,9,3,2] [] [] t146225 = true := by
  dsimp only [t146225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178787_ok]
  decide +kernel
def t146224 : CertTree := (.conflictDup 1 3 4 6)
theorem t146224_ok : checkTreeNode 12 85 12 [1,7,10,0,6,11,4,0,9,3,2] [] [] t146224 = true := by
  decide +kernel
def t146223 : CertTree := (.conflictDup 1 3 3 5)
theorem t146223_ok : checkTreeNode 12 85 12 [1,7,10,11,6,0,4,0,9,3,2] [] [] t146223 = true := by
  decide +kernel
def t146222 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t146222_ok : checkTreeNode 12 85 12 [1,7,10,0,6,0,4,0,9,3,2] [11] [] t146222 = true := by
  decide +kernel
def t146221 : CertTree := (.conflictDup 4 6 8 11)
theorem t146221_ok : checkTreeNode 12 85 12 [1,7,0,0,6,10,4,9,11,3,2] [] [] t146221 = true := by
  decide +kernel
def t146220 : CertTree := (.branch false t178784 [(2,t178785),(8,t178786)])
theorem t146220_ok : checkTreeNode 12 85 12 [1,7,0,11,6,10,4,9,0,3,2] [] [] t146220 = true := by
  dsimp only [t146220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178784_ok,t178785_ok,t178786_ok]
  decide +kernel
def t146219 : CertTree := (.branch false t178781 [(3,t178782),(8,t178783)])
theorem t146219_ok : checkTreeNode 12 85 12 [1,7,11,0,6,10,4,9,0,3,2] [] [] t146219 = true := by
  dsimp only [t146219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178781_ok,t178782_ok,t178783_ok]
  decide +kernel
def t146218 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t146218_ok : checkTreeNode 12 85 12 [1,7,0,0,6,10,4,9,0,3,2] [11] [] t146218 = true := by
  decide +kernel
def t146217 : CertTree := (.conflictDup 3 5 8 11)
theorem t146217_ok : checkTreeNode 12 85 12 [1,7,0,10,6,0,4,9,11,3,2] [] [] t146217 = true := by
  decide +kernel
def t146216 : CertTree := (.branch false t178778 [(2,t178779),(8,t178780)])
theorem t146216_ok : checkTreeNode 12 85 12 [1,7,0,10,6,11,4,9,0,3,2] [] [] t146216 = true := by
  dsimp only [t146216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178778_ok,t178779_ok,t178780_ok]
  decide +kernel
def t146215 : CertTree := (.branch false t178775 [(5,t178776),(8,t178777)])
theorem t146215_ok : checkTreeNode 12 85 12 [1,7,11,10,6,0,4,9,0,3,2] [] [] t146215 = true := by
  dsimp only [t146215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178775_ok,t178776_ok,t178777_ok]
  decide +kernel
def t146214 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t146214_ok : checkTreeNode 12 85 12 [1,7,0,10,6,0,4,9,0,3,2] [11] [] t146214 = true := by
  decide +kernel
def t146213 : CertTree := (.branch false t178772 [(3,t178773),(5,t178774)])
theorem t146213_ok : checkTreeNode 12 85 12 [1,7,10,0,6,0,4,9,11,3,2] [] [] t146213 = true := by
  dsimp only [t146213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178772_ok,t178773_ok,t178774_ok]
  decide +kernel
def t146212 : CertTree := (.conflictDup 1 3 4 6)
theorem t146212_ok : checkTreeNode 12 85 12 [1,7,10,0,6,11,4,9,0,3,2] [] [] t146212 = true := by
  decide +kernel
def t146211 : CertTree := (.conflictDup 1 3 3 5)
theorem t146211_ok : checkTreeNode 12 85 12 [1,7,10,11,6,0,4,9,0,3,2] [] [] t146211 = true := by
  decide +kernel
def t146210 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t146210_ok : checkTreeNode 12 85 12 [1,7,10,0,6,0,4,9,0,3,2] [11] [] t146210 = true := by
  decide +kernel
def t146209 : CertTree := (.conflictDup 6 8 8 10)
theorem t146209_ok : checkTreeNode 12 85 12 [1,7,0,0,6,9,4,10,11,3,2] [] [] t146209 = true := by
  decide +kernel
def t146208 : CertTree := (.branch false t178769 [(2,t178770),(8,t178771)])
theorem t146208_ok : checkTreeNode 12 85 12 [1,7,0,11,6,9,4,10,0,3,2] [] [] t146208 = true := by
  dsimp only [t146208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178769_ok,t178770_ok,t178771_ok]
  decide +kernel
def t146207 : CertTree := (.conflictDup 0 3 4 7)
theorem t146207_ok : checkTreeNode 12 85 12 [1,7,11,0,6,9,4,10,0,3,2] [] [] t146207 = true := by
  decide +kernel
def t146206 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t146206_ok : checkTreeNode 12 85 12 [1,7,0,0,6,9,4,10,0,3,2] [11] [] t146206 = true := by
  decide +kernel
def t146205 : CertTree := (.conflictDup 3 5 8 11)
theorem t146205_ok : checkTreeNode 12 85 12 [1,7,0,10,6,9,4,0,11,3,2] [] [] t146205 = true := by
  decide +kernel
def t146204 : CertTree := (.conflictDup 4 6 6 8)
theorem t146204_ok : checkTreeNode 12 85 12 [1,7,0,10,6,9,4,11,0,3,2] [] [] t146204 = true := by
  decide +kernel
def t146203 : CertTree := (.conflictDup 0 3 4 7)
theorem t146203_ok : checkTreeNode 12 85 12 [1,7,11,10,6,9,4,0,0,3,2] [] [] t146203 = true := by
  decide +kernel
def t146202 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t146202_ok : checkTreeNode 12 85 12 [1,7,0,10,6,9,4,0,0,3,2] [11] [] t146202 = true := by
  decide +kernel
def t146201 : CertTree := (.dual 2 [(1,p 0x44841c2908)] [])
theorem t146201_ok : checkTreeNode 12 85 12 [1,7,10,0,6,9,4,0,11,3,2] [] [] t146201 = true := by
  decide +kernel
def t146200 : CertTree := (.conflictDup 4 6 6 8)
theorem t146200_ok : checkTreeNode 12 85 12 [1,7,10,0,6,9,4,11,0,3,2] [] [] t146200 = true := by
  decide +kernel
def t146199 : CertTree := (.conflictDup 1 3 3 5)
theorem t146199_ok : checkTreeNode 12 85 12 [1,7,10,11,6,9,4,0,0,3,2] [] [] t146199 = true := by
  decide +kernel
def t146198 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t146198_ok : checkTreeNode 12 85 12 [1,7,10,0,6,9,4,0,0,3,2] [11] [] t146198 = true := by
  decide +kernel
def t146197 : CertTree := (.conflictDup 6 8 8 10)
theorem t146197_ok : checkTreeNode 12 85 12 [1,7,0,9,6,0,4,10,11,3,2] [] [] t146197 = true := by
  decide +kernel
def t146196 : CertTree := (.conflictDup 3 5 5 7)
theorem t146196_ok : checkTreeNode 12 85 12 [1,7,0,9,6,11,4,10,0,3,2] [] [] t146196 = true := by
  decide +kernel
def t146195 : CertTree := (.branch false t178766 [(5,t178767),(8,t178768)])
theorem t146195_ok : checkTreeNode 12 85 12 [1,7,11,9,6,0,4,10,0,3,2] [] [] t146195 = true := by
  dsimp only [t146195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178766_ok,t178767_ok,t178768_ok]
  decide +kernel
def t146194 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t146194_ok : checkTreeNode 12 85 12 [1,7,0,9,6,0,4,10,0,3,2] [11] [] t146194 = true := by
  decide +kernel
def t146193 : CertTree := (.conflictDup 4 6 8 11)
theorem t146193_ok : checkTreeNode 12 85 12 [1,7,0,9,6,10,4,0,11,3,2] [] [] t146193 = true := by
  decide +kernel
def t146192 : CertTree := (.conflictDup 3 5 6 8)
theorem t146192_ok : checkTreeNode 12 85 12 [1,7,0,9,6,10,4,11,0,3,2] [] [] t146192 = true := by
  decide +kernel
def t146191 : CertTree := (.conflictDup 2 4 4 7)
theorem t146191_ok : checkTreeNode 12 85 12 [1,7,11,9,6,10,4,0,0,3,2] [] [] t146191 = true := by
  decide +kernel
def t146190 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t146190_ok : checkTreeNode 12 85 12 [1,7,0,9,6,10,4,0,0,3,2] [11] [] t146190 = true := by
  decide +kernel
def t146189 : CertTree := (.branch false t178763 [(5,t178764),(7,t178765)])
theorem t146189_ok : checkTreeNode 12 85 12 [1,7,10,9,6,0,4,0,11,3,2] [] [] t146189 = true := by
  dsimp only [t146189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178763_ok,t178764_ok,t178765_ok]
  decide +kernel
def t146188 : CertTree := (.conflictDup 3 5 6 8)
theorem t146188_ok : checkTreeNode 12 85 12 [1,7,10,9,6,0,4,11,0,3,2] [] [] t146188 = true := by
  decide +kernel
def t146187 : CertTree := (.conflictDup 3 5 5 7)
theorem t146187_ok : checkTreeNode 12 85 12 [1,7,10,9,6,11,4,0,0,3,2] [] [] t146187 = true := by
  decide +kernel
def t146186 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t146186_ok : checkTreeNode 12 85 12 [1,7,10,9,6,0,4,0,0,3,2] [11] [] t146186 = true := by
  decide +kernel
def t146185 : CertTree := (.conflictDup 6 8 8 11)
theorem t146185_ok : checkTreeNode 12 85 12 [1,7,9,0,6,0,4,11,10,3,2] [] [] t146185 = true := by
  decide +kernel
def t146184 : CertTree := (.conflictDup 5 7 8 11)
theorem t146184_ok : checkTreeNode 12 85 12 [1,7,9,0,6,11,4,0,10,3,2] [] [] t146184 = true := by
  decide +kernel
def t146183 : CertTree := (.conflictDup 0 3 3 5)
theorem t146183_ok : checkTreeNode 12 85 12 [1,7,9,11,6,0,4,0,10,3,2] [] [] t146183 = true := by
  decide +kernel
def t146182 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t146182_ok : checkTreeNode 12 85 12 [1,7,9,0,6,0,4,0,10,3,2] [11] [] t146182 = true := by
  decide +kernel
def t146181 : CertTree := (.conflictDup 1 3 8 11)
theorem t146181_ok : checkTreeNode 12 85 12 [1,7,9,0,6,0,4,10,11,3,2] [] [] t146181 = true := by
  decide +kernel
def t146180 : CertTree := (.conflictDup 0 3 4 6)
theorem t146180_ok : checkTreeNode 12 85 12 [1,7,9,0,6,11,4,10,0,3,2] [] [] t146180 = true := by
  decide +kernel
def t146179 : CertTree := (.conflictDup 0 3 3 5)
theorem t146179_ok : checkTreeNode 12 85 12 [1,7,9,11,6,0,4,10,0,3,2] [] [] t146179 = true := by
  decide +kernel
def t146178 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t146178_ok : checkTreeNode 12 85 12 [1,7,9,0,6,0,4,10,0,3,2] [11] [] t146178 = true := by
  decide +kernel
def t146177 : CertTree := (.conflictDup 2 5 7 11)
theorem t146177_ok : checkTreeNode 12 85 12 [1,0,9,6,8,0,4,11,7,3,2] [] [] t146177 = true := by
  decide +kernel
def t146176 : CertTree := (.conflictDup 2 4 5 7)
theorem t146176_ok : checkTreeNode 12 85 12 [1,0,9,6,8,11,4,0,7,3,2] [] [] t146176 = true := by
  decide +kernel
def t146175 : CertTree := (.conflictDup 0 2 8 11)
theorem t146175_ok : checkTreeNode 12 85 12 [1,11,9,6,8,0,4,0,7,3,2] [] [] t146175 = true := by
  decide +kernel
def t146174 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t146174_ok : checkTreeNode 12 85 12 [1,0,9,6,8,0,4,0,7,3,2] [11] [] t146174 = true := by
  decide +kernel
def t146173 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146173_ok : checkTreeNode 12 85 12 [1,0,8,6,0,9,4,11,7,3,2] [] [] t146173 = true := by
  decide +kernel
def t146172 : CertTree := (.advance 8 11 t178762)
theorem t146172_ok : checkTreeNode 12 85 12 [1,0,8,6,11,9,4,0,7,3,2] [] [] t146172 = true := by
  dsimp only [t146172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178762_ok]
  decide +kernel
def t146171 : CertTree := (.conflictDup 0 2 8 11)
theorem t146171_ok : checkTreeNode 12 85 12 [1,11,8,6,0,9,4,0,7,3,2] [] [] t146171 = true := by
  decide +kernel
def t146170 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t146170_ok : checkTreeNode 12 85 12 [1,0,8,6,0,9,4,0,7,3,2] [11] [] t146170 = true := by
  decide +kernel
def t146169 : CertTree := (.conflictDup 2 5 7 11)
theorem t146169_ok : checkTreeNode 12 85 12 [1,0,8,6,9,0,4,11,7,3,2] [] [] t146169 = true := by
  decide +kernel
def t146168 : CertTree := (.conflictDup 3 5 5 7)
theorem t146168_ok : checkTreeNode 12 85 12 [1,0,8,6,9,11,4,0,7,3,2] [] [] t146168 = true := by
  decide +kernel
def t146167 : CertTree := (.conflictDup 0 2 8 11)
theorem t146167_ok : checkTreeNode 12 85 12 [1,11,8,6,9,0,4,0,7,3,2] [] [] t146167 = true := by
  decide +kernel
def t146166 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t146166_ok : checkTreeNode 12 85 12 [1,0,8,6,9,0,4,0,7,3,2] [11] [] t146166 = true := by
  decide +kernel
def t146165 : CertTree := (.dual 10000 [(526,p 0x9a239482c418820c2),(1053,p 0x89e294824418820c2)] [])
theorem t146165_ok : checkTreeNode 12 85 12 [1,8,0,6,0,0,4,11,7,3,2] [] [] t146165 = true := by
  decide +kernel
def t146164 : CertTree := (.dual 1 [(1,p 0x10840529418c6)] [])
theorem t146164_ok : checkTreeNode 12 85 12 [1,8,0,6,0,11,4,0,7,3,2] [] [] t146164 = true := by
  decide +kernel
def t146163 : CertTree := (.advance 8 11 t178761)
theorem t146163_ok : checkTreeNode 12 85 12 [1,8,0,6,11,0,4,0,7,3,2] [] [] t146163 = true := by
  dsimp only [t146163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178761_ok]
  decide +kernel
def t146162 : CertTree := (.advance 8 11 t178760)
theorem t146162_ok : checkTreeNode 12 85 12 [1,8,11,6,0,0,4,0,7,3,2] [] [] t146162 = true := by
  dsimp only [t146162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178760_ok]
  decide +kernel
def t146161 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t146161_ok : checkTreeNode 12 85 12 [1,8,0,6,0,0,4,0,7,3,2] [11] [] t146161 = true := by
  decide +kernel
def t146160 : CertTree := (.advance 5 7 t178759)
theorem t146160_ok : checkTreeNode 12 85 12 [1,9,0,6,0,8,4,7,0,3,2] [] [] t146160 = true := by
  dsimp only [t146160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178759_ok]
  decide +kernel
def t146159 : CertTree := (.branch false t178755 [(2,t178756),(5,t178757),(8,t178758)])
theorem t146159_ok : checkTreeNode 12 85 12 [1,9,0,6,8,0,4,7,0,3,2] [] [] t146159 = true := by
  dsimp only [t146159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178755_ok,t178756_ok,t178757_ok,t178758_ok]
  decide +kernel
def t146158 : CertTree := (.branch false t178751 [(4,t178752),(5,t178753),(8,t178754)])
theorem t146158_ok : checkTreeNode 12 85 12 [1,9,8,6,0,0,4,7,0,3,2] [] [] t146158 = true := by
  dsimp only [t146158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178751_ok,t178752_ok,t178753_ok,t178754_ok]
  decide +kernel
def t146157 : CertTree := (.branch false t178747 [(2,t178748),(4,t178749),(8,t178750)])
theorem t146157_ok : checkTreeNode 12 85 12 [1,8,0,6,0,10,4,7,0,3,2] [] [] t146157 = true := by
  dsimp only [t146157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178747_ok,t178748_ok,t178749_ok,t178750_ok]
  decide +kernel
def t146156 : CertTree := (.branch false t178743 [(2,t178744),(5,t178745),(8,t178746)])
theorem t146156_ok : checkTreeNode 12 85 12 [1,8,0,6,10,0,4,7,0,3,2] [] [] t146156 = true := by
  dsimp only [t146156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178743_ok,t178744_ok,t178745_ok,t178746_ok]
  decide +kernel
def t146155 : CertTree := (.branch false t178739 [(4,t178740),(5,t178741),(8,t178742)])
theorem t146155_ok : checkTreeNode 12 85 12 [1,8,10,6,0,0,4,7,0,3,2] [] [] t146155 = true := by
  dsimp only [t146155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178739_ok,t178740_ok,t178741_ok,t178742_ok]
  decide +kernel
def t106570 : CertTree := (.conflictDup 6 8 8 11)
theorem t106570_ok : checkTreeNode 12 85 11 [1,7,0,0,6,0,4,10,9,3,2] [] [] t106570 = true := by
  decide +kernel
def t106569 : CertTree := (.conflictDup 5 7 8 11)
theorem t106569_ok : checkTreeNode 12 85 11 [1,7,0,0,6,10,4,0,9,3,2] [] [] t106569 = true := by
  decide +kernel
def t106568 : CertTree := (.branch false t146226 [(2,t146227),(5,t146228),(7,t146229)])
theorem t106568_ok : checkTreeNode 12 85 11 [1,7,0,10,6,0,4,0,9,3,2] [] [] t106568 = true := by
  dsimp only [t106568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146226_ok,t146227_ok,t146228_ok,t146229_ok]
  decide +kernel
def t106567 : CertTree := (.branch false t146222 [(3,t146223),(5,t146224),(7,t146225)])
theorem t106567_ok : checkTreeNode 12 85 11 [1,7,10,0,6,0,4,0,9,3,2] [] [] t106567 = true := by
  dsimp only [t106567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146222_ok,t146223_ok,t146224_ok,t146225_ok]
  decide +kernel
def t106566 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t106566_ok : checkTreeNode 12 85 11 [1,7,0,0,6,0,4,0,9,3,2] [10] [] t106566 = true := by
  decide +kernel
def t106565 : CertTree := (.conflictDup 6 8 8 10)
theorem t106565_ok : checkTreeNode 12 85 11 [1,7,0,0,6,0,4,9,10,3,2] [] [] t106565 = true := by
  decide +kernel
def t106564 : CertTree := (.branch false t146218 [(2,t146219),(3,t146220),(8,t146221)])
theorem t106564_ok : checkTreeNode 12 85 11 [1,7,0,0,6,10,4,9,0,3,2] [] [] t106564 = true := by
  dsimp only [t106564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146218_ok,t146219_ok,t146220_ok,t146221_ok]
  decide +kernel
def t106563 : CertTree := (.branch false t146214 [(2,t146215),(5,t146216),(8,t146217)])
theorem t106563_ok : checkTreeNode 12 85 11 [1,7,0,10,6,0,4,9,0,3,2] [] [] t106563 = true := by
  dsimp only [t106563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146214_ok,t146215_ok,t146216_ok,t146217_ok]
  decide +kernel
def t106562 : CertTree := (.branch false t146210 [(3,t146211),(5,t146212),(8,t146213)])
theorem t106562_ok : checkTreeNode 12 85 11 [1,7,10,0,6,0,4,9,0,3,2] [] [] t106562 = true := by
  dsimp only [t106562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146210_ok,t146211_ok,t146212_ok,t146213_ok]
  decide +kernel
def t106561 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t106561_ok : checkTreeNode 12 85 11 [1,7,0,0,6,0,4,9,0,3,2] [10] [] t106561 = true := by
  decide +kernel
def t106560 : CertTree := (.conflictDup 4 6 8 11)
theorem t106560_ok : checkTreeNode 12 85 11 [1,7,0,0,6,9,4,0,10,3,2] [] [] t106560 = true := by
  decide +kernel
def t106559 : CertTree := (.branch false t146206 [(2,t146207),(3,t146208),(8,t146209)])
theorem t106559_ok : checkTreeNode 12 85 11 [1,7,0,0,6,9,4,10,0,3,2] [] [] t106559 = true := by
  dsimp only [t106559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146206_ok,t146207_ok,t146208_ok,t146209_ok]
  decide +kernel
def t106558 : CertTree := (.branch false t146202 [(2,t146203),(7,t146204),(8,t146205)])
theorem t106558_ok : checkTreeNode 12 85 11 [1,7,0,10,6,9,4,0,0,3,2] [] [] t106558 = true := by
  dsimp only [t106558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146202_ok,t146203_ok,t146204_ok,t146205_ok]
  decide +kernel
def t106557 : CertTree := (.branch false t146198 [(3,t146199),(7,t146200),(8,t146201)])
theorem t106557_ok : checkTreeNode 12 85 11 [1,7,10,0,6,9,4,0,0,3,2] [] [] t106557 = true := by
  dsimp only [t106557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146198_ok,t146199_ok,t146200_ok,t146201_ok]
  decide +kernel
def t106556 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t106556_ok : checkTreeNode 12 85 11 [1,7,0,0,6,9,4,0,0,3,2] [10] [] t106556 = true := by
  decide +kernel
def t106555 : CertTree := (.conflictDup 3 5 8 11)
theorem t106555_ok : checkTreeNode 12 85 11 [1,7,0,9,6,0,4,0,10,3,2] [] [] t106555 = true := by
  decide +kernel
def t106554 : CertTree := (.branch false t146194 [(2,t146195),(5,t146196),(8,t146197)])
theorem t106554_ok : checkTreeNode 12 85 11 [1,7,0,9,6,0,4,10,0,3,2] [] [] t106554 = true := by
  dsimp only [t106554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146194_ok,t146195_ok,t146196_ok,t146197_ok]
  decide +kernel
def t106553 : CertTree := (.branch false t146190 [(2,t146191),(7,t146192),(8,t146193)])
theorem t106553_ok : checkTreeNode 12 85 11 [1,7,0,9,6,10,4,0,0,3,2] [] [] t106553 = true := by
  dsimp only [t106553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146190_ok,t146191_ok,t146192_ok,t146193_ok]
  decide +kernel
def t106552 : CertTree := (.branch false t146186 [(5,t146187),(7,t146188),(8,t146189)])
theorem t106552_ok : checkTreeNode 12 85 11 [1,7,10,9,6,0,4,0,0,3,2] [] [] t106552 = true := by
  dsimp only [t106552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146186_ok,t146187_ok,t146188_ok,t146189_ok]
  decide +kernel
def t106551 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t106551_ok : checkTreeNode 12 85 11 [1,7,0,9,6,0,4,0,0,3,2] [10] [] t106551 = true := by
  decide +kernel
def t106550 : CertTree := (.branch false t146182 [(3,t146183),(5,t146184),(7,t146185)])
theorem t106550_ok : checkTreeNode 12 85 11 [1,7,9,0,6,0,4,0,10,3,2] [] [] t106550 = true := by
  dsimp only [t106550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146182_ok,t146183_ok,t146184_ok,t146185_ok]
  decide +kernel
def t106549 : CertTree := (.branch false t146178 [(3,t146179),(5,t146180),(8,t146181)])
theorem t106549_ok : checkTreeNode 12 85 11 [1,7,9,0,6,0,4,10,0,3,2] [] [] t106549 = true := by
  dsimp only [t106549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146178_ok,t146179_ok,t146180_ok,t146181_ok]
  decide +kernel
def t106548 : CertTree := (.conflictDup 1 3 4 6)
theorem t106548_ok : checkTreeNode 12 85 11 [1,7,9,0,6,10,4,0,0,3,2] [] [] t106548 = true := by
  decide +kernel
def t106547 : CertTree := (.conflictDup 1 3 3 5)
theorem t106547_ok : checkTreeNode 12 85 11 [1,7,9,10,6,0,4,0,0,3,2] [] [] t106547 = true := by
  decide +kernel
def t106546 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t106546_ok : checkTreeNode 12 85 11 [1,7,9,0,6,0,4,0,0,3,2] [10] [] t106546 = true := by
  decide +kernel
def t106545 : CertTree := (.branch false t146174 [(1,t146175),(5,t146176),(7,t146177)])
theorem t106545_ok : checkTreeNode 12 85 11 [1,0,9,6,8,0,4,0,7,3,2] [] [] t106545 = true := by
  dsimp only [t106545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146174_ok,t146175_ok,t146176_ok,t146177_ok]
  decide +kernel
def t106544 : CertTree := (.branch false t146170 [(1,t146171),(4,t146172),(7,t146173)])
theorem t106544_ok : checkTreeNode 12 85 11 [1,0,8,6,0,9,4,0,7,3,2] [] [] t106544 = true := by
  dsimp only [t106544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146170_ok,t146171_ok,t146172_ok,t146173_ok]
  decide +kernel
def t106543 : CertTree := (.branch false t146166 [(1,t146167),(5,t146168),(7,t146169)])
theorem t106543_ok : checkTreeNode 12 85 11 [1,0,8,6,9,0,4,0,7,3,2] [] [] t106543 = true := by
  dsimp only [t106543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146166_ok,t146167_ok,t146168_ok,t146169_ok]
  decide +kernel
def t106542 : CertTree := (.branch false t146161 [(2,t146162),(4,t146163),(5,t146164),(7,t146165)])
theorem t106542_ok : checkTreeNode 12 85 11 [1,8,0,6,0,0,4,0,7,3,2] [] [] t106542 = true := by
  dsimp only [t106542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146161_ok,t146162_ok,t146163_ok,t146164_ok,t146165_ok]
  decide +kernel
def t106541 : CertTree := (.conflictDup 2 4 8 11)
theorem t106541_ok : checkTreeNode 12 85 11 [1,0,9,6,0,8,4,7,10,3,2] [] [] t106541 = true := by
  decide +kernel
def t106540 : CertTree := (.dual 10001 [(556,p 0x5cb4a05a4e29261a3082),(555,p 0x2e5a502527162882)] [])
theorem t106540_ok : checkTreeNode 12 85 11 [1,0,9,6,10,8,4,7,0,3,2] [] [] t106540 = true := by
  decide +kernel
def t106539 : CertTree := (.conflictDup 0 2 6 8)
theorem t106539_ok : checkTreeNode 12 85 11 [1,10,9,6,0,8,4,7,0,3,2] [] [] t106539 = true := by
  decide +kernel
def t106538 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t106538_ok : checkTreeNode 12 85 11 [1,0,9,6,0,8,4,7,0,3,2] [10] [] t106538 = true := by
  decide +kernel
def t106537 : CertTree := (.advance 6 8 t146160)
theorem t106537_ok : checkTreeNode 12 85 11 [1,9,0,6,0,8,4,7,0,3,2] [] [] t106537 = true := by
  dsimp only [t106537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146160_ok]
  decide +kernel
def t106536 : CertTree := (.advance 6 8 t146159)
theorem t106536_ok : checkTreeNode 12 85 11 [1,9,0,6,8,0,4,7,0,3,2] [] [] t106536 = true := by
  dsimp only [t106536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146159_ok]
  decide +kernel
def t106535 : CertTree := (.conflictDup 5 7 8 10)
theorem t106535_ok : checkTreeNode 12 85 11 [1,0,8,6,0,9,4,7,10,3,2] [] [] t106535 = true := by
  decide +kernel
def t106534 : CertTree := (.dual 10001 [(556,p 0x5cb4a05a4e29261a3082),(555,p 0x2e5a502527162882)] [])
theorem t106534_ok : checkTreeNode 12 85 11 [1,0,8,6,10,9,4,7,0,3,2] [] [] t106534 = true := by
  decide +kernel
def t106533 : CertTree := (.conflictDup 0 2 6 8)
theorem t106533_ok : checkTreeNode 12 85 11 [1,10,8,6,0,9,4,7,0,3,2] [] [] t106533 = true := by
  decide +kernel
def t106532 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t106532_ok : checkTreeNode 12 85 11 [1,0,8,6,0,9,4,7,0,3,2] [10] [] t106532 = true := by
  decide +kernel
def t106531 : CertTree := (.advance 6 8 t146158)
theorem t106531_ok : checkTreeNode 12 85 11 [1,9,8,6,0,0,4,7,0,3,2] [] [] t106531 = true := by
  dsimp only [t106531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146158_ok]
  decide +kernel
def t106530 : CertTree := (.dual 7 [(1,p 0x89e39482c418820c2)] [])
theorem t106530_ok : checkTreeNode 12 85 11 [1,8,0,6,0,0,4,7,10,3,2] [] [] t106530 = true := by
  decide +kernel
def t106529 : CertTree := (.advance 6 8 t146157)
theorem t106529_ok : checkTreeNode 12 85 11 [1,8,0,6,0,10,4,7,0,3,2] [] [] t106529 = true := by
  dsimp only [t106529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146157_ok]
  decide +kernel
def t106528 : CertTree := (.advance 6 8 t146156)
theorem t106528_ok : checkTreeNode 12 85 11 [1,8,0,6,10,0,4,7,0,3,2] [] [] t106528 = true := by
  dsimp only [t106528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146156_ok]
  decide +kernel
def t106527 : CertTree := (.advance 6 8 t146155)
theorem t106527_ok : checkTreeNode 12 85 11 [1,8,10,6,0,0,4,7,0,3,2] [] [] t106527 = true := by
  dsimp only [t106527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146155_ok]
  decide +kernel
def t106526 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106526_ok : checkTreeNode 12 85 11 [1,8,0,6,0,0,4,7,0,3,2] [10] [] t106526 = true := by
  decide +kernel
def t68531 : CertTree := (.branch false t106566 [(2,t106567),(3,t106568),(5,t106569),(7,t106570)])
theorem t68531_ok : checkTreeNode 12 85 10 [1,7,0,0,6,0,4,0,9,3,2] [] [] t68531 = true := by
  dsimp only [t68531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106566_ok,t106567_ok,t106568_ok,t106569_ok,t106570_ok]
  decide +kernel
def t68530 : CertTree := (.branch false t106561 [(2,t106562),(3,t106563),(5,t106564),(8,t106565)])
theorem t68530_ok : checkTreeNode 12 85 10 [1,7,0,0,6,0,4,9,0,3,2] [] [] t68530 = true := by
  dsimp only [t68530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106561_ok,t106562_ok,t106563_ok,t106564_ok,t106565_ok]
  decide +kernel
def t68529 : CertTree := (.branch false t106556 [(2,t106557),(3,t106558),(7,t106559),(8,t106560)])
theorem t68529_ok : checkTreeNode 12 85 10 [1,7,0,0,6,9,4,0,0,3,2] [] [] t68529 = true := by
  dsimp only [t68529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106556_ok,t106557_ok,t106558_ok,t106559_ok,t106560_ok]
  decide +kernel
def t68528 : CertTree := (.branch false t106551 [(2,t106552),(5,t106553),(7,t106554),(8,t106555)])
theorem t68528_ok : checkTreeNode 12 85 10 [1,7,0,9,6,0,4,0,0,3,2] [] [] t68528 = true := by
  dsimp only [t68528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106551_ok,t106552_ok,t106553_ok,t106554_ok,t106555_ok]
  decide +kernel
def t68527 : CertTree := (.branch false t106546 [(3,t106547),(5,t106548),(7,t106549),(8,t106550)])
theorem t68527_ok : checkTreeNode 12 85 10 [1,7,9,0,6,0,4,0,0,3,2] [] [] t68527 = true := by
  dsimp only [t68527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106546_ok,t106547_ok,t106548_ok,t106549_ok,t106550_ok]
  decide +kernel
def t68526 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t68526_ok : checkTreeNode 12 85 10 [1,7,0,0,6,0,4,0,0,3,2] [9] [] t68526 = true := by
  decide +kernel
def t68525 : CertTree := (.dual 48 [(2,p 0x99062873106962882),(1,p 0x88e62863105922082),(2,p 0x88e62863104922082),(3,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t68525_ok : checkTreeNode 12 85 10 [1,0,0,6,8,0,4,9,7,3,2] [] [] t68525 = true := by
  decide +kernel
def t68524 : CertTree := (.dual 10006 [(455,p 0x2e5a0e2d061282884107962882),(1818,p 0x842048a1082),(1363,p 0x842038a1082)] [])
theorem t68524_ok : checkTreeNode 12 85 10 [1,0,0,6,8,9,4,0,7,3,2] [] [] t68524 = true := by
  decide +kernel
def t68523 : CertTree := (.advance 8 10 t106545)
theorem t68523_ok : checkTreeNode 12 85 10 [1,0,9,6,8,0,4,0,7,3,2] [] [] t68523 = true := by
  dsimp only [t68523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106545_ok]
  decide +kernel
def t68522 : CertTree := (.conflictDup 0 2 8 10)
theorem t68522_ok : checkTreeNode 12 85 10 [1,9,0,6,8,0,4,0,7,3,2] [] [] t68522 = true := by
  decide +kernel
def t68521 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t68521_ok : checkTreeNode 12 85 10 [1,0,0,6,8,0,4,0,7,3,2] [9] [] t68521 = true := by
  decide +kernel
def t68520 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t68520_ok : checkTreeNode 12 85 10 [1,0,8,6,0,0,4,9,7,3,2] [] [] t68520 = true := by
  decide +kernel
def t68519 : CertTree := (.advance 8 10 t106544)
theorem t68519_ok : checkTreeNode 12 85 10 [1,0,8,6,0,9,4,0,7,3,2] [] [] t68519 = true := by
  dsimp only [t68519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106544_ok]
  decide +kernel
def t68518 : CertTree := (.advance 8 10 t106543)
theorem t68518_ok : checkTreeNode 12 85 10 [1,0,8,6,9,0,4,0,7,3,2] [] [] t68518 = true := by
  dsimp only [t68518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106543_ok]
  decide +kernel
def t68517 : CertTree := (.conflictDup 0 2 8 10)
theorem t68517_ok : checkTreeNode 12 85 10 [1,9,8,6,0,0,4,0,7,3,2] [] [] t68517 = true := by
  decide +kernel
def t68516 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t68516_ok : checkTreeNode 12 85 10 [1,0,8,6,0,0,4,0,7,3,2] [9] [] t68516 = true := by
  decide +kernel
def t68515 : CertTree := (.advance 8 10 t106542)
theorem t68515_ok : checkTreeNode 12 85 10 [1,8,0,6,0,0,4,0,7,3,2] [] [] t68515 = true := by
  dsimp only [t68515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106542_ok]
  decide +kernel
def t68514 : CertTree := (.conflictDup 5 7 8 10)
theorem t68514_ok : checkTreeNode 12 85 10 [1,0,0,6,0,8,4,7,9,3,2] [] [] t68514 = true := by
  decide +kernel
def t68513 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882),(1,p 0xa1082)] [])
theorem t68513_ok : checkTreeNode 12 85 10 [1,0,0,6,9,8,4,7,0,3,2] [] [] t68513 = true := by
  decide +kernel
def t68512 : CertTree := (.branch false t106538 [(1,t106539),(4,t106540),(8,t106541)])
theorem t68512_ok : checkTreeNode 12 85 10 [1,0,9,6,0,8,4,7,0,3,2] [] [] t68512 = true := by
  dsimp only [t68512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106538_ok,t106539_ok,t106540_ok,t106541_ok]
  decide +kernel
def t68511 : CertTree := (.advance 0 2 t106537)
theorem t68511_ok : checkTreeNode 12 85 10 [1,9,0,6,0,8,4,7,0,3,2] [] [] t68511 = true := by
  dsimp only [t68511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106537_ok]
  decide +kernel
def t68510 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t68510_ok : checkTreeNode 12 85 10 [1,0,0,6,0,8,4,7,0,3,2] [9] [] t68510 = true := by
  decide +kernel
def t68509 : CertTree := (.conflictDup 3 5 8 11)
theorem t68509_ok : checkTreeNode 12 85 10 [1,0,0,6,8,0,4,7,9,3,2] [] [] t68509 = true := by
  decide +kernel
def t68508 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882),(1,p 0xa1082)] [])
theorem t68508_ok : checkTreeNode 12 85 10 [1,0,0,6,8,9,4,7,0,3,2] [] [] t68508 = true := by
  decide +kernel
def t68507 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e448314398818c3162882)] [])
theorem t68507_ok : checkTreeNode 12 85 10 [1,0,9,6,8,0,4,7,0,3,2] [] [] t68507 = true := by
  decide +kernel
def t68506 : CertTree := (.advance 0 2 t106536)
theorem t68506_ok : checkTreeNode 12 85 10 [1,9,0,6,8,0,4,7,0,3,2] [] [] t68506 = true := by
  dsimp only [t68506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106536_ok]
  decide +kernel
def t68505 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873106962882),(1,p 0xb96940949c88e62863105922082),(2,p 0x5cb4a088e62863104922082),(3,p 0x5a523c631438e1882),(1,p 0x18c60a1082)] [])
theorem t68505_ok : checkTreeNode 12 85 10 [1,0,0,6,8,0,4,7,0,3,2] [9] [] t68505 = true := by
  decide +kernel
def t68504 : CertTree := (.conflictDup 2 4 8 11)
theorem t68504_ok : checkTreeNode 12 85 10 [1,0,8,6,0,0,4,7,9,3,2] [] [] t68504 = true := by
  decide +kernel
def t68503 : CertTree := (.branch false t106532 [(1,t106533),(4,t106534),(8,t106535)])
theorem t68503_ok : checkTreeNode 12 85 10 [1,0,8,6,0,9,4,7,0,3,2] [] [] t68503 = true := by
  dsimp only [t68503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106532_ok,t106533_ok,t106534_ok,t106535_ok]
  decide +kernel
def t68502 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t68502_ok : checkTreeNode 12 85 10 [1,0,8,6,9,0,4,7,0,3,2] [] [] t68502 = true := by
  decide +kernel
def t68501 : CertTree := (.advance 0 2 t106531)
theorem t68501_ok : checkTreeNode 12 85 10 [1,9,8,6,0,0,4,7,0,3,2] [] [] t68501 = true := by
  dsimp only [t68501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106531_ok]
  decide +kernel
def t68500 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t68500_ok : checkTreeNode 12 85 10 [1,0,8,6,0,0,4,7,0,3,2] [9] [] t68500 = true := by
  decide +kernel
def t68499 : CertTree := (.branch false t106526 [(2,t106527),(4,t106528),(5,t106529),(8,t106530)])
theorem t68499_ok : checkTreeNode 12 85 10 [1,8,0,6,0,0,4,7,0,3,2] [] [] t68499 = true := by
  dsimp only [t68499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106526_ok,t106527_ok,t106528_ok,t106529_ok,t106530_ok]
  decide +kernel
def t36757 : CertTree := (.branch false t68526 [(2,t68527),(3,t68528),(5,t68529),(7,t68530),(8,t68531)])
theorem t36757_ok : checkTreeNode 12 85 9 [1,7,0,0,6,0,4,0,0,3,2] [] [] t36757 = true := by
  dsimp only [t36757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68526_ok,t68527_ok,t68528_ok,t68529_ok,t68530_ok,t68531_ok]
  decide +kernel
def t36756 : CertTree := (.conflictDup 6 8 8 11)
theorem t36756_ok : checkTreeNode 12 85 9 [1,0,0,6,0,0,4,8,7,3,2] [] [] t36756 = true := by
  decide +kernel
def t36755 : CertTree := (.conflictDup 5 7 8 11)
theorem t36755_ok : checkTreeNode 12 85 9 [1,0,0,6,0,8,4,0,7,3,2] [] [] t36755 = true := by
  decide +kernel
def t36754 : CertTree := (.branch false t68521 [(1,t68522),(2,t68523),(5,t68524),(7,t68525)])
theorem t36754_ok : checkTreeNode 12 85 9 [1,0,0,6,8,0,4,0,7,3,2] [] [] t36754 = true := by
  dsimp only [t36754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68521_ok,t68522_ok,t68523_ok,t68524_ok,t68525_ok]
  decide +kernel
def t36753 : CertTree := (.branch false t68516 [(1,t68517),(4,t68518),(5,t68519),(7,t68520)])
theorem t36753_ok : checkTreeNode 12 85 9 [1,0,8,6,0,0,4,0,7,3,2] [] [] t36753 = true := by
  dsimp only [t36753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68516_ok,t68517_ok,t68518_ok,t68519_ok,t68520_ok]
  decide +kernel
def t36752 : CertTree := (.advance 0 2 t68515)
theorem t36752_ok : checkTreeNode 12 85 9 [1,8,0,6,0,0,4,0,7,3,2] [] [] t36752 = true := by
  dsimp only [t36752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68515_ok]
  decide +kernel
def t36751 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t36751_ok : checkTreeNode 12 85 9 [1,0,0,6,0,0,4,0,7,3,2] [8] [] t36751 = true := by
  decide +kernel
def t36750 : CertTree := (.conflictDup 6 8 8 10)
theorem t36750_ok : checkTreeNode 12 85 9 [1,0,0,6,0,0,4,7,8,3,2] [] [] t36750 = true := by
  decide +kernel
def t36749 : CertTree := (.branch false t68510 [(1,t68511),(2,t68512),(4,t68513),(8,t68514)])
theorem t36749_ok : checkTreeNode 12 85 9 [1,0,0,6,0,8,4,7,0,3,2] [] [] t36749 = true := by
  dsimp only [t36749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68510_ok,t68511_ok,t68512_ok,t68513_ok,t68514_ok]
  decide +kernel
def t36748 : CertTree := (.branch false t68505 [(1,t68506),(2,t68507),(5,t68508),(8,t68509)])
theorem t36748_ok : checkTreeNode 12 85 9 [1,0,0,6,8,0,4,7,0,3,2] [] [] t36748 = true := by
  dsimp only [t36748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68505_ok,t68506_ok,t68507_ok,t68508_ok,t68509_ok]
  decide +kernel
def t36747 : CertTree := (.branch false t68500 [(1,t68501),(4,t68502),(5,t68503),(8,t68504)])
theorem t36747_ok : checkTreeNode 12 85 9 [1,0,8,6,0,0,4,7,0,3,2] [] [] t36747 = true := by
  dsimp only [t36747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68500_ok,t68501_ok,t68502_ok,t68503_ok,t68504_ok]
  decide +kernel
def t36746 : CertTree := (.advance 0 2 t68499)
theorem t36746_ok : checkTreeNode 12 85 9 [1,8,0,6,0,0,4,7,0,3,2] [] [] t36746 = true := by
  dsimp only [t36746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68499_ok]
  decide +kernel
def t36745 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t36745_ok : checkTreeNode 12 85 9 [1,0,0,6,0,0,4,7,0,3,2] [8] [] t36745 = true := by
  decide +kernel
def t18553 : CertTree := (.advance 0 2 t36757)
theorem t18553_ok : checkTreeNode 12 85 8 [1,7,0,0,6,0,4,0,0,3,2] [] [] t18553 = true := by
  dsimp only [t18553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36757_ok]
  decide +kernel
def t18552 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t18552_ok : checkTreeNode 12 85 8 [1,0,0,0,6,0,4,0,0,3,2] [7] [] t18552 = true := by
  decide +kernel
def t18551 : CertTree := (.branch false t36751 [(1,t36752),(2,t36753),(4,t36754),(5,t36755),(7,t36756)])
theorem t18551_ok : checkTreeNode 12 85 8 [1,0,0,6,0,0,4,0,7,3,2] [] [] t18551 = true := by
  dsimp only [t18551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36751_ok,t36752_ok,t36753_ok,t36754_ok,t36755_ok,t36756_ok]
  decide +kernel
def t18550 : CertTree := (.branch false t36745 [(1,t36746),(2,t36747),(4,t36748),(5,t36749),(8,t36750)])
theorem t18550_ok : checkTreeNode 12 85 8 [1,0,0,6,0,0,4,7,0,3,2] [] [] t18550 = true := by
  dsimp only [t18550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36745_ok,t36746_ok,t36747_ok,t36748_ok,t36749_ok,t36750_ok]
  decide +kernel
end Pure12L85
