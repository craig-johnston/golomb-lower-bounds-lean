import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203479 : CertTree := (.conflictDup 6 8 8 11)
theorem t203479_ok : checkTreeNode 12 85 15 [1,9,12,7,0,5,3,14,11,2,4] [] [] t203479 = true := by
  decide +kernel
def t203478 : CertTree := (.conflictDup 0 3 4 7)
theorem t203478_ok : checkTreeNode 12 85 15 [1,9,12,7,14,5,3,0,11,2,4] [] [] t203478 = true := by
  decide +kernel
def t203477 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t203477_ok : checkTreeNode 12 85 15 [1,9,12,7,0,5,3,0,11,2,4] [14] [] t203477 = true := by
  decide +kernel
def t190861 : CertTree := (.conflictDup 0 4 7 10)
theorem t190861_ok : checkTreeNode 12 85 14 [1,10,9,7,0,5,3,13,12,2,4] [] [] t190861 = true := by
  decide +kernel
def t190860 : CertTree := (.conflictDup 4 6 8 11)
theorem t190860_ok : checkTreeNode 12 85 14 [1,10,9,7,13,5,3,0,12,2,4] [] [] t190860 = true := by
  decide +kernel
def t190859 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t190859_ok : checkTreeNode 12 85 14 [1,10,9,7,0,5,3,0,12,2,4] [13] [] t190859 = true := by
  decide +kernel
def t190858 : CertTree := (.branch false t203477 [(4,t203478),(7,t203479)])
theorem t190858_ok : checkTreeNode 12 85 14 [1,9,12,7,0,5,3,0,11,2,4] [] [] t190858 = true := by
  dsimp only [t190858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203477_ok,t203478_ok,t203479_ok]
  decide +kernel
def t190857 : CertTree := (.conflictDup 6 8 8 10)
theorem t190857_ok : checkTreeNode 12 85 14 [1,10,7,9,0,5,3,12,13,2,4] [] [] t190857 = true := by
  decide +kernel
def t190856 : CertTree := (.conflictDup 0 3 4 6)
theorem t190856_ok : checkTreeNode 12 85 14 [1,10,7,9,13,5,3,12,0,2,4] [] [] t190856 = true := by
  decide +kernel
def t190855 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t190855_ok : checkTreeNode 12 85 14 [1,10,7,9,0,5,3,12,0,2,4] [13] [] t190855 = true := by
  decide +kernel
def t165855 : CertTree := (.branch false t190859 [(4,t190860),(7,t190861)])
theorem t165855_ok : checkTreeNode 12 85 13 [1,10,9,7,0,5,3,0,12,2,4] [] [] t165855 = true := by
  dsimp only [t165855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190859_ok,t190860_ok,t190861_ok]
  decide +kernel
def t165854 : CertTree := (.conflictDup 0 3 5 8)
theorem t165854_ok : checkTreeNode 12 85 13 [1,10,9,7,0,5,3,12,0,2,4] [] [] t165854 = true := by
  decide +kernel
def t165853 : CertTree := (.conflictDup 0 3 4 7)
theorem t165853_ok : checkTreeNode 12 85 13 [1,10,9,7,12,5,3,0,0,2,4] [] [] t165853 = true := by
  decide +kernel
def t165852 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t165852_ok : checkTreeNode 12 85 13 [1,10,9,7,0,5,3,0,0,2,4] [12] [] t165852 = true := by
  decide +kernel
def t165851 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t165851_ok : checkTreeNode 12 85 13 [1,9,0,7,0,5,3,12,11,2,4] [] [] t165851 = true := by
  decide +kernel
def t165850 : CertTree := (.conflictDup 4 6 8 11)
theorem t165850_ok : checkTreeNode 12 85 13 [1,9,0,7,12,5,3,0,11,2,4] [] [] t165850 = true := by
  decide +kernel
def t165849 : CertTree := (.advance 8 10 t190858)
theorem t165849_ok : checkTreeNode 12 85 13 [1,9,12,7,0,5,3,0,11,2,4] [] [] t165849 = true := by
  dsimp only [t165849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190858_ok]
  decide +kernel
def t165848 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t165848_ok : checkTreeNode 12 85 13 [1,9,0,7,0,5,3,0,11,2,4] [12] [] t165848 = true := by
  decide +kernel
def t165847 : CertTree := (.conflictDup 3 5 8 11)
theorem t165847_ok : checkTreeNode 12 85 13 [1,9,0,7,11,5,3,0,12,2,4] [] [] t165847 = true := by
  decide +kernel
def t165846 : CertTree := (.dual 14 [(1,p 0x172d2816938b498524a3c618830c2)] [])
theorem t165846_ok : checkTreeNode 12 85 13 [1,9,0,7,11,5,3,12,0,2,4] [] [] t165846 = true := by
  decide +kernel
def t165845 : CertTree := (.conflictDup 2 4 4 7)
theorem t165845_ok : checkTreeNode 12 85 13 [1,9,12,7,11,5,3,0,0,2,4] [] [] t165845 = true := by
  decide +kernel
def t165844 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t165844_ok : checkTreeNode 12 85 13 [1,9,0,7,11,5,3,0,0,2,4] [12] [] t165844 = true := by
  decide +kernel
def t165843 : CertTree := (.conflictDup 2 4 8 11)
theorem t165843_ok : checkTreeNode 12 85 13 [1,9,11,7,0,5,3,0,12,2,4] [] [] t165843 = true := by
  decide +kernel
def t165842 : CertTree := (.conflictDup 1 3 5 8)
theorem t165842_ok : checkTreeNode 12 85 13 [1,9,11,7,0,5,3,12,0,2,4] [] [] t165842 = true := by
  decide +kernel
def t165841 : CertTree := (.conflictDup 1 3 4 7)
theorem t165841_ok : checkTreeNode 12 85 13 [1,9,11,7,12,5,3,0,0,2,4] [] [] t165841 = true := by
  decide +kernel
def t165840 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t165840_ok : checkTreeNode 12 85 13 [1,9,11,7,0,5,3,0,0,2,4] [12] [] t165840 = true := by
  decide +kernel
def t165839 : CertTree := (.conflictDup 0 3 8 11)
theorem t165839_ok : checkTreeNode 12 85 13 [1,10,7,9,0,5,3,0,12,2,4] [] [] t165839 = true := by
  decide +kernel
def t165838 : CertTree := (.branch false t190855 [(4,t190856),(8,t190857)])
theorem t165838_ok : checkTreeNode 12 85 13 [1,10,7,9,0,5,3,12,0,2,4] [] [] t165838 = true := by
  dsimp only [t165838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190855_ok,t190856_ok,t190857_ok]
  decide +kernel
def t165837 : CertTree := (.conflictDup 1 3 4 6)
theorem t165837_ok : checkTreeNode 12 85 13 [1,10,7,9,12,5,3,0,0,2,4] [] [] t165837 = true := by
  decide +kernel
def t165836 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t165836_ok : checkTreeNode 12 85 13 [1,10,7,9,0,5,3,0,0,2,4] [12] [] t165836 = true := by
  decide +kernel
def t129479 : CertTree := (.branch false t165852 [(4,t165853),(7,t165854),(8,t165855)])
theorem t129479_ok : checkTreeNode 12 85 12 [1,10,9,7,0,5,3,0,0,2,4] [] [] t129479 = true := by
  dsimp only [t129479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165852_ok,t165853_ok,t165854_ok,t165855_ok]
  decide +kernel
def t129478 : CertTree := (.branch false t165848 [(2,t165849),(4,t165850),(7,t165851)])
theorem t129478_ok : checkTreeNode 12 85 12 [1,9,0,7,0,5,3,0,11,2,4] [] [] t129478 = true := by
  dsimp only [t129478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165848_ok,t165849_ok,t165850_ok,t165851_ok]
  decide +kernel
def t129477 : CertTree := (.dual 9999 [(667,p 0x5cb4a05a4e2d262241483c518828c2),(166,p 0x5cb4a05a4e2d262239482c418820c2)] [])
theorem t129477_ok : checkTreeNode 12 85 12 [1,9,0,7,0,5,3,11,0,2,4] [] [] t129477 = true := by
  decide +kernel
def t129476 : CertTree := (.branch false t165844 [(2,t165845),(7,t165846),(8,t165847)])
theorem t129476_ok : checkTreeNode 12 85 12 [1,9,0,7,11,5,3,0,0,2,4] [] [] t129476 = true := by
  dsimp only [t129476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165844_ok,t165845_ok,t165846_ok,t165847_ok]
  decide +kernel
def t129475 : CertTree := (.branch false t165840 [(4,t165841),(7,t165842),(8,t165843)])
theorem t129475_ok : checkTreeNode 12 85 12 [1,9,11,7,0,5,3,0,0,2,4] [] [] t129475 = true := by
  dsimp only [t129475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165840_ok,t165841_ok,t165842_ok,t165843_ok]
  decide +kernel
def t129474 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t129474_ok : checkTreeNode 12 85 12 [1,9,0,7,0,5,3,0,0,2,4] [11] [] t129474 = true := by
  decide +kernel
def t129473 : CertTree := (.branch false t165836 [(4,t165837),(7,t165838),(8,t165839)])
theorem t129473_ok : checkTreeNode 12 85 12 [1,10,7,9,0,5,3,0,0,2,4] [] [] t129473 = true := by
  dsimp only [t129473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165836_ok,t165837_ok,t165838_ok,t165839_ok]
  decide +kernel
def t91907 : CertTree := (.conflictDup 2 4 8 11)
theorem t91907_ok : checkTreeNode 12 85 11 [1,0,9,7,0,5,3,0,10,2,4] [] [] t91907 = true := by
  decide +kernel
def t91906 : CertTree := (.dual 84 [(1,p 0x5cb4a05a4e2d2622414820a31e3882),(6,p 0x5cb4a05a4e2d262241481ca3122082)] [])
theorem t91906_ok : checkTreeNode 12 85 11 [1,0,9,7,0,5,3,10,0,2,4] [] [] t91906 = true := by
  decide +kernel
def t91905 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t91905_ok : checkTreeNode 12 85 11 [1,0,9,7,10,5,3,0,0,2,4] [] [] t91905 = true := by
  decide +kernel
def t91904 : CertTree := (.advance 0 2 t129479)
theorem t91904_ok : checkTreeNode 12 85 11 [1,10,9,7,0,5,3,0,0,2,4] [] [] t91904 = true := by
  dsimp only [t91904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129479_ok]
  decide +kernel
def t91903 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t91903_ok : checkTreeNode 12 85 11 [1,0,9,7,0,5,3,0,0,2,4] [10] [] t91903 = true := by
  decide +kernel
def t91902 : CertTree := (.branch false t129474 [(2,t129475),(4,t129476),(7,t129477),(8,t129478)])
theorem t91902_ok : checkTreeNode 12 85 11 [1,9,0,7,0,5,3,0,0,2,4] [] [] t91902 = true := by
  dsimp only [t91902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129474_ok,t129475_ok,t129476_ok,t129477_ok,t129478_ok]
  decide +kernel
def t91901 : CertTree := (.conflictDup 2 4 8 11)
theorem t91901_ok : checkTreeNode 12 85 11 [1,0,7,9,0,5,3,0,10,2,4] [] [] t91901 = true := by
  decide +kernel
def t91900 : CertTree := (.dual 84 [(1,p 0x5cb4a05a4e2d2622414820a31e3882),(6,p 0x5cb4a05a4e2d262241481ca3122082)] [])
theorem t91900_ok : checkTreeNode 12 85 11 [1,0,7,9,0,5,3,10,0,2,4] [] [] t91900 = true := by
  decide +kernel
def t91899 : CertTree := (.dual 10000 [(106,p 0x5d72d0716830b414420821031e3882),(639,p 0x175cb41c420c2105162882),(851,p 0x5d121070e1882),(106,p 0x25290a1082)] [])
theorem t91899_ok : checkTreeNode 12 85 11 [1,0,7,9,10,5,3,0,0,2,4] [] [] t91899 = true := by
  decide +kernel
def t91898 : CertTree := (.advance 0 2 t129473)
theorem t91898_ok : checkTreeNode 12 85 11 [1,10,7,9,0,5,3,0,0,2,4] [] [] t91898 = true := by
  dsimp only [t91898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129473_ok]
  decide +kernel
def t91897 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t91897_ok : checkTreeNode 12 85 11 [1,0,7,9,0,5,3,0,0,2,4] [10] [] t91897 = true := by
  decide +kernel
def t55480 : CertTree := (.dual 10000 [(769,p 0x5cb41c5a0c4472907922082),(1154,p 0x629438a1082),(1539,p 0x38a1082)] [])
theorem t55480_ok : checkTreeNode 12 85 10 [1,0,0,7,0,5,3,0,9,2,4] [] [] t55480 = true := by
  decide +kernel
def t55479 : CertTree := (.dual 9997 [(476,p 0xb96940b49c5a4c44829079a3082),(357,p 0xb96940b49c5a4c4472905922082),(1310,p 0x38a1082)] [])
theorem t55479_ok : checkTreeNode 12 85 10 [1,0,0,7,0,5,3,9,0,2,4] [] [] t55479 = true := by
  decide +kernel
def t55478 : CertTree := (.dual 10006 [(556,p 0xbae5a0e2d0610828841079e3882),(1111,p 0x1744841c38a1082),(555,p 0x38a1082)] [])
theorem t55478_ok : checkTreeNode 12 85 10 [1,0,0,7,9,5,3,0,0,2,4] [] [] t55478 = true := by
  decide +kernel
def t55477 : CertTree := (.branch false t91903 [(1,t91904),(4,t91905),(7,t91906),(8,t91907)])
theorem t55477_ok : checkTreeNode 12 85 10 [1,0,9,7,0,5,3,0,0,2,4] [] [] t55477 = true := by
  dsimp only [t55477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91903_ok,t91904_ok,t91905_ok,t91906_ok,t91907_ok]
  decide +kernel
def t55476 : CertTree := (.advance 0 2 t91902)
theorem t55476_ok : checkTreeNode 12 85 10 [1,9,0,7,0,5,3,0,0,2,4] [] [] t55476 = true := by
  dsimp only [t55476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91902_ok]
  decide +kernel
def t55475 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t55475_ok : checkTreeNode 12 85 10 [1,0,0,7,0,5,3,0,0,2,4] [9] [] t55475 = true := by
  decide +kernel
def t55474 : CertTree := (.dual 9998 [(714,p 0x5cb41c5a0c44f1c83122082),(357,p 0x22420e3c910830e1882),(1786,p 0xb10840a1082),(357,p 0x10840a1082)] [])
theorem t55474_ok : checkTreeNode 12 85 10 [1,0,7,0,0,5,3,0,9,2,4] [] [] t55474 = true := by
  decide +kernel
def t55473 : CertTree := (.dual 50 [(2,p 0xb96940b49c5a4c4511c83162882),(1,p 0xb96940b49c5a4c44f1c83122082),(7,p 0x525234910830e1882)] [])
theorem t55473_ok : checkTreeNode 12 85 10 [1,0,7,0,0,5,3,9,0,2,4] [] [] t55473 = true := by
  decide +kernel
def t55472 : CertTree := (.dual 10003 [(417,p 0xbae5a0e2d0610828f1c83162882),(1250,p 0x5d1210710830b10830e1882),(416,p 0x2e890838b10830e1882)] [])
theorem t55472_ok : checkTreeNode 12 85 10 [1,0,7,0,9,5,3,0,0,2,4] [] [] t55472 = true := by
  decide +kernel
def t55471 : CertTree := (.branch false t91897 [(1,t91898),(4,t91899),(7,t91900),(8,t91901)])
theorem t55471_ok : checkTreeNode 12 85 10 [1,0,7,9,0,5,3,0,0,2,4] [] [] t55471 = true := by
  dsimp only [t55471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91897_ok,t91898_ok,t91899_ok,t91900_ok,t91901_ok]
  decide +kernel
def t55470 : CertTree := (.dual 10000 [(3333,p 0x2e89083884187922106),(3334,p 0x2108)] [])
theorem t55470_ok : checkTreeNode 12 85 10 [1,9,7,0,0,5,3,0,0,2,4] [] [] t55470 = true := by
  decide +kernel
def t55469 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t55469_ok : checkTreeNode 12 85 10 [1,0,7,0,0,5,3,0,0,2,4] [9] [] t55469 = true := by
  decide +kernel
def t29681 : CertTree := (.branch false t55475 [(1,t55476),(2,t55477),(4,t55478),(7,t55479),(8,t55480)])
theorem t29681_ok : checkTreeNode 12 85 9 [1,0,0,7,0,5,3,0,0,2,4] [] [] t29681 = true := by
  dsimp only [t29681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55475_ok,t55476_ok,t55477_ok,t55478_ok,t55479_ok,t55480_ok]
  decide +kernel
def t29680 : CertTree := (.branch false t55469 [(1,t55470),(3,t55471),(4,t55472),(7,t55473),(8,t55474)])
theorem t29680_ok : checkTreeNode 12 85 9 [1,0,7,0,0,5,3,0,0,2,4] [] [] t29680 = true := by
  dsimp only [t29680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55469_ok,t55470_ok,t55471_ok,t55472_ok,t55473_ok,t55474_ok]
  decide +kernel
def t15114 : CertTree := (.dual 10000 [(165,p 0xb96838b41889e7922082),(549,p 0xb96838a41879e7922082),(165,p 0xb96838a41879248e1882),(2528,p 0x59238a1082)] [])
theorem t15114_ok : checkTreeNode 12 85 8 [1,0,0,0,0,5,3,0,7,2,4] [] [] t15114 = true := by
  decide +kernel
def t15113 : CertTree := (.dual 9998 [(833,p 0x172d2816938b49889e6922082),(1250,p 0x69238a1082),(1250,p 0x1238a1082)] [])
theorem t15113_ok : checkTreeNode 12 85 8 [1,0,0,0,0,5,3,7,0,2,4] [] [] t15113 = true := by
  decide +kernel
def t15112 : CertTree := (.dual 10000 [(51,p 0x175cb41c5a0c2d052a89e3882),(306,p 0x175cb41c5a0c2d052289e3882),(51,p 0x175cb41c5a0c2d052279a3082),(51,p 0x5d121071a38e1882),(1157,p 0x5d121071638e1882),(51,p 0x2e421014840a1082),(136,p 0x421010840a1082)] [])
theorem t15112_ok : checkTreeNode 12 85 8 [1,0,0,0,7,5,3,0,0,2,4] [] [] t15112 = true := by
  decide +kernel
def t15111 : CertTree := (.advance 5 7 t29681)
theorem t15111_ok : checkTreeNode 12 85 8 [1,0,0,7,0,5,3,0,0,2,4] [] [] t15111 = true := by
  dsimp only [t15111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29681_ok]
  decide +kernel
def t15110 : CertTree := (.advance 5 7 t29680)
theorem t15110_ok : checkTreeNode 12 85 8 [1,0,7,0,0,5,3,0,0,2,4] [] [] t15110 = true := by
  dsimp only [t15110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29680_ok]
  decide +kernel
def t15109 : CertTree := (.conflictDup 0 2 5 7)
theorem t15109_ok : checkTreeNode 12 85 8 [1,7,0,0,0,5,3,0,0,2,4] [] [] t15109 = true := by
  decide +kernel
def t15108 : CertTree := (.dual 48 [(2,p 0x2eb96838941889e6962882),(1,p 0x2eb92838841879a5922082),(2,p 0x2eb90838841879a4922082),(3,p 0x1744841c69638e1882),(1,p 0x10840b10840a1082)] [])
theorem t15108_ok : checkTreeNode 12 85 8 [1,0,0,0,0,5,3,0,0,2,4] [7] [] t15108 = true := by
  decide +kernel
def t7104 : CertTree := (.branch false t15108 [(1,t15109),(2,t15110),(3,t15111),(4,t15112),(7,t15113),(8,t15114)])
theorem t7104_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,3,0,0,2,4] [] [] t7104 = true := by
  dsimp only [t7104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15108_ok,t15109_ok,t15110_ok,t15111_ok,t15112_ok,t15113_ok,t15114_ok]
  decide +kernel
def t2818 : CertTree := (.conflictDup 0 2 9 11)
theorem t2818_ok : checkTreeNode 12 85 6 [1,5,0,0,0,0,0,3,0,2,4] [] [] t2818 = true := by
  decide +kernel
def t2817 : CertTree := (.dual 48 [(2,p 0x5cb4a0ba689e6962882),(1,p 0x5cb4a09a279a5922082),(2,p 0x5cb4a08a279a4922082),(3,p 0xb4a489e69638e1882),(1,p 0xf34b10840a1082)] [])
theorem t2817_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,0,3,0,2,4] [5] [] t2817 = true := by
  decide +kernel
def t2783 : CertTree := (.dual 9998 [(357,p 0x172d072a89e7962882),(357,p 0x172d072279a5922082),(357,p 0x1729071e79658e1882),(358,p 0x1e59238a1082),(1428,p 0x1a59238a1082)] [])
theorem t2783_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,3,0,5,2,4] [] [] t2783 = true := by
  decide +kernel
def t2782 : CertTree := (.dual 9999 [(370,p 0x2e5a502d272289e5962882),(741,p 0x2e5a502d272289a5922082),(926,p 0x1e59238a1082),(185,p 0x59238a1082),(185,p 0x38a1082)] [])
theorem t2782_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,3,5,0,2,4] [] [] t2782 = true := by
  decide +kernel
def t2781 : CertTree := (.advance 9 11 t7104)
theorem t2781_ok : checkTreeNode 12 85 6 [1,0,0,0,0,5,3,0,0,2,4] [] [] t2781 = true := by
  dsimp only [t2781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7104_ok]
  decide +kernel
end Pure12L85
