import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203115 : CertTree := (.conflictDup 3 7 7 10)
theorem t203115_ok : checkTreeNode 12 85 15 [1,7,0,6,11,5,4,14,2,10,3] [] [] t203115 = true := by
  decide +kernel
def t203114 : CertTree := (.conflictDup 2 4 4 7)
theorem t203114_ok : checkTreeNode 12 85 15 [1,7,14,6,11,5,4,0,2,10,3] [] [] t203114 = true := by
  decide +kernel
def t203113 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203113_ok : checkTreeNode 12 85 15 [1,7,0,6,11,5,4,0,2,10,3] [14] [] t203113 = true := by
  decide +kernel
def t203112 : CertTree := (.conflictDup 1 3 6 8)
theorem t203112_ok : checkTreeNode 12 85 15 [1,7,11,6,0,5,4,14,2,10,3] [] [] t203112 = true := by
  decide +kernel
def t203111 : CertTree := (.conflictDup 0 3 4 6)
theorem t203111_ok : checkTreeNode 12 85 15 [1,7,11,6,14,5,4,0,2,10,3] [] [] t203111 = true := by
  decide +kernel
def t203110 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t203110_ok : checkTreeNode 12 85 15 [1,7,11,6,0,5,4,0,2,10,3] [14] [] t203110 = true := by
  decide +kernel
def t203109 : CertTree := (.conflictDup 4 6 7 9)
theorem t203109_ok : checkTreeNode 12 85 15 [1,6,0,8,11,5,4,14,2,10,3] [] [] t203109 = true := by
  decide +kernel
def t203108 : CertTree := (.conflictDup 1 3 4 7)
theorem t203108_ok : checkTreeNode 12 85 15 [1,6,14,8,11,5,4,0,2,10,3] [] [] t203108 = true := by
  decide +kernel
def t203107 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203107_ok : checkTreeNode 12 85 15 [1,6,0,8,11,5,4,0,2,10,3] [14] [] t203107 = true := by
  decide +kernel
def t203106 : CertTree := (.conflictDup 0 4 7 10)
theorem t203106_ok : checkTreeNode 12 85 15 [1,6,11,8,0,5,4,14,2,10,3] [] [] t203106 = true := by
  decide +kernel
def t203105 : CertTree := (.conflictDup 2 4 4 6)
theorem t203105_ok : checkTreeNode 12 85 15 [1,6,11,8,14,5,4,0,2,10,3] [] [] t203105 = true := by
  decide +kernel
def t203104 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t203104_ok : checkTreeNode 12 85 15 [1,6,11,8,0,5,4,0,2,10,3] [14] [] t203104 = true := by
  decide +kernel
def t190112 : CertTree := (.conflictDup 4 6 7 10)
theorem t190112_ok : checkTreeNode 12 85 14 [1,0,6,12,9,11,4,13,2,5,3] [] [] t190112 = true := by
  decide +kernel
def t190111 : CertTree := (.conflictDup 0 3 4 6)
theorem t190111_ok : checkTreeNode 12 85 14 [1,13,6,12,9,11,4,0,2,5,3] [] [] t190111 = true := by
  decide +kernel
def t190110 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t190110_ok : checkTreeNode 12 85 14 [1,0,6,12,9,11,4,0,2,5,3] [13] [] t190110 = true := by
  decide +kernel
def t190109 : CertTree := (.branch false t203113 [(2,t203114),(7,t203115)])
theorem t190109_ok : checkTreeNode 12 85 14 [1,7,0,6,11,5,4,0,2,10,3] [] [] t190109 = true := by
  dsimp only [t190109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203113_ok,t203114_ok,t203115_ok]
  decide +kernel
def t190108 : CertTree := (.branch false t203110 [(4,t203111),(7,t203112)])
theorem t190108_ok : checkTreeNode 12 85 14 [1,7,11,6,0,5,4,0,2,10,3] [] [] t190108 = true := by
  dsimp only [t190108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203110_ok,t203111_ok,t203112_ok]
  decide +kernel
def t190107 : CertTree := (.branch false t203107 [(2,t203108),(7,t203109)])
theorem t190107_ok : checkTreeNode 12 85 14 [1,6,0,8,11,5,4,0,2,10,3] [] [] t190107 = true := by
  dsimp only [t190107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203107_ok,t203108_ok,t203109_ok]
  decide +kernel
def t190106 : CertTree := (.branch false t203104 [(4,t203105),(7,t203106)])
theorem t190106_ok : checkTreeNode 12 85 14 [1,6,11,8,0,5,4,0,2,10,3] [] [] t190106 = true := by
  dsimp only [t190106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203104_ok,t203105_ok,t203106_ok]
  decide +kernel
def t164149 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t164149_ok : checkTreeNode 12 85 13 [1,0,6,0,9,11,4,12,2,5,3] [] [] t164149 = true := by
  decide +kernel
def t164148 : CertTree := (.branch false t190110 [(1,t190111),(7,t190112)])
theorem t164148_ok : checkTreeNode 12 85 13 [1,0,6,12,9,11,4,0,2,5,3] [] [] t164148 = true := by
  dsimp only [t164148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190110_ok,t190111_ok,t190112_ok]
  decide +kernel
def t164147 : CertTree := (.dual 5 [(1,p 0x152507162106),(2,p 0x2108)] [])
theorem t164147_ok : checkTreeNode 12 85 13 [1,12,6,0,9,11,4,0,2,5,3] [] [] t164147 = true := by
  decide +kernel
def t164146 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t164146_ok : checkTreeNode 12 85 13 [1,0,6,0,9,11,4,0,2,5,3] [12] [] t164146 = true := by
  decide +kernel
def t164145 : CertTree := (.advance 9 11 t190109)
theorem t164145_ok : checkTreeNode 12 85 13 [1,7,0,6,11,5,4,0,2,10,3] [] [] t164145 = true := by
  dsimp only [t164145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190109_ok]
  decide +kernel
def t164144 : CertTree := (.advance 9 11 t190108)
theorem t164144_ok : checkTreeNode 12 85 13 [1,7,11,6,0,5,4,0,2,10,3] [] [] t164144 = true := by
  dsimp only [t164144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190108_ok]
  decide +kernel
def t164143 : CertTree := (.advance 9 11 t190107)
theorem t164143_ok : checkTreeNode 12 85 13 [1,6,0,8,11,5,4,0,2,10,3] [] [] t164143 = true := by
  dsimp only [t164143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190107_ok]
  decide +kernel
def t164142 : CertTree := (.advance 9 11 t190106)
theorem t164142_ok : checkTreeNode 12 85 13 [1,6,11,8,0,5,4,0,2,10,3] [] [] t164142 = true := by
  dsimp only [t164142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190106_ok]
  decide +kernel
def t164141 : CertTree := (.conflictDup 7 9 9 11)
theorem t164141_ok : checkTreeNode 12 85 13 [1,6,0,8,10,5,4,12,2,11,3] [] [] t164141 = true := by
  decide +kernel
def t164140 : CertTree := (.conflictDup 0 3 4 7)
theorem t164140_ok : checkTreeNode 12 85 13 [1,6,12,8,10,5,4,0,2,11,3] [] [] t164140 = true := by
  decide +kernel
def t164139 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t164139_ok : checkTreeNode 12 85 13 [1,6,0,8,10,5,4,0,2,11,3] [12] [] t164139 = true := by
  decide +kernel
def t126725 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t126725_ok : checkTreeNode 12 85 12 [1,0,6,0,9,0,4,11,2,5,3] [] [] t126725 = true := by
  decide +kernel
def t126724 : CertTree := (.branch false t164146 [(1,t164147),(3,t164148),(7,t164149)])
theorem t126724_ok : checkTreeNode 12 85 12 [1,0,6,0,9,11,4,0,2,5,3] [] [] t126724 = true := by
  dsimp only [t126724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164146_ok,t164147_ok,t164148_ok,t164149_ok]
  decide +kernel
def t126723 : CertTree := (.dual 8 [(1,p 0x172d071e398a18c4122082),(1,p 0x18c60a1082)] [])
theorem t126723_ok : checkTreeNode 12 85 12 [1,0,6,11,9,0,4,0,2,5,3] [] [] t126723 = true := by
  decide +kernel
def t126722 : CertTree := (.dual 5 [(1,p 0xa92838f18c5162106),(2,p 0x63182108)] [])
theorem t126722_ok : checkTreeNode 12 85 12 [1,11,6,0,9,0,4,0,2,5,3] [] [] t126722 = true := by
  decide +kernel
def t126721 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t126721_ok : checkTreeNode 12 85 12 [1,0,6,0,9,0,4,0,2,5,3] [11] [] t126721 = true := by
  decide +kernel
def t126720 : CertTree := (.conflictDup 7 9 9 11)
theorem t126720_ok : checkTreeNode 12 85 12 [1,7,0,6,0,5,4,11,2,10,3] [] [] t126720 = true := by
  decide +kernel
def t126719 : CertTree := (.advance 8 10 t164145)
theorem t126719_ok : checkTreeNode 12 85 12 [1,7,0,6,11,5,4,0,2,10,3] [] [] t126719 = true := by
  dsimp only [t126719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164145_ok]
  decide +kernel
def t126718 : CertTree := (.advance 8 10 t164144)
theorem t126718_ok : checkTreeNode 12 85 12 [1,7,11,6,0,5,4,0,2,10,3] [] [] t126718 = true := by
  dsimp only [t126718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164144_ok]
  decide +kernel
def t126717 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t126717_ok : checkTreeNode 12 85 12 [1,7,0,6,0,5,4,0,2,10,3] [11] [] t126717 = true := by
  decide +kernel
def t126716 : CertTree := (.conflictDup 7 9 9 11)
theorem t126716_ok : checkTreeNode 12 85 12 [1,6,0,8,0,5,4,11,2,10,3] [] [] t126716 = true := by
  decide +kernel
def t126715 : CertTree := (.advance 8 10 t164143)
theorem t126715_ok : checkTreeNode 12 85 12 [1,6,0,8,11,5,4,0,2,10,3] [] [] t126715 = true := by
  dsimp only [t126715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164143_ok]
  decide +kernel
def t126714 : CertTree := (.advance 8 10 t164142)
theorem t126714_ok : checkTreeNode 12 85 12 [1,6,11,8,0,5,4,0,2,10,3] [] [] t126714 = true := by
  dsimp only [t126714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164142_ok]
  decide +kernel
def t126713 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t126713_ok : checkTreeNode 12 85 12 [1,6,0,8,0,5,4,0,2,10,3] [11] [] t126713 = true := by
  decide +kernel
def t126712 : CertTree := (.branch false t164139 [(2,t164140),(7,t164141)])
theorem t126712_ok : checkTreeNode 12 85 12 [1,6,0,8,10,5,4,0,2,11,3] [] [] t126712 = true := by
  dsimp only [t126712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164139_ok,t164140_ok,t164141_ok]
  decide +kernel
def t126711 : CertTree := (.conflictDup 4 6 6 8)
theorem t126711_ok : checkTreeNode 12 85 12 [1,6,0,8,10,5,4,11,2,0,3] [] [] t126711 = true := by
  decide +kernel
def t126710 : CertTree := (.conflictDup 2 4 4 7)
theorem t126710_ok : checkTreeNode 12 85 12 [1,6,11,8,10,5,4,0,2,0,3] [] [] t126710 = true := by
  decide +kernel
def t126709 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t126709_ok : checkTreeNode 12 85 12 [1,6,0,8,10,5,4,0,2,0,3] [11] [] t126709 = true := by
  decide +kernel
def t126708 : CertTree := (.conflictDup 1 3 8 11)
theorem t126708_ok : checkTreeNode 12 85 12 [1,6,10,8,0,5,4,0,2,11,3] [] [] t126708 = true := by
  decide +kernel
def t126707 : CertTree := (.conflictDup 0 3 6 9)
theorem t126707_ok : checkTreeNode 12 85 12 [1,6,10,8,0,5,4,11,2,0,3] [] [] t126707 = true := by
  decide +kernel
def t126706 : CertTree := (.conflictDup 1 3 4 6)
theorem t126706_ok : checkTreeNode 12 85 12 [1,6,10,8,11,5,4,0,2,0,3] [] [] t126706 = true := by
  decide +kernel
def t126705 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t126705_ok : checkTreeNode 12 85 12 [1,6,10,8,0,5,4,0,2,0,3] [11] [] t126705 = true := by
  decide +kernel
def t89941 : CertTree := (.branch false t126721 [(1,t126722),(3,t126723),(5,t126724),(7,t126725)])
theorem t89941_ok : checkTreeNode 12 85 11 [1,0,6,0,9,0,4,0,2,5,3] [] [] t89941 = true := by
  dsimp only [t89941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126721_ok,t126722_ok,t126723_ok,t126724_ok,t126725_ok]
  decide +kernel
def t89940 : CertTree := (.branch false t126717 [(2,t126718),(4,t126719),(7,t126720)])
theorem t89940_ok : checkTreeNode 12 85 11 [1,7,0,6,0,5,4,0,2,10,3] [] [] t89940 = true := by
  dsimp only [t89940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126717_ok,t126718_ok,t126719_ok,t126720_ok]
  decide +kernel
def t89939 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t89939_ok : checkTreeNode 12 85 11 [1,7,0,6,0,5,4,10,2,0,3] [] [] t89939 = true := by
  decide +kernel
def t89938 : CertTree := (.dual 34 [(2,p 0xb96a4972d071683094144a083c718838c2),(1,p 0x5cb5244a1024318818c2)] [])
theorem t89938_ok : checkTreeNode 12 85 11 [1,7,0,6,10,5,4,0,2,0,3] [] [] t89938 = true := by
  decide +kernel
def t89937 : CertTree := (.dual 7 [(1,p 0x2e5a9254941c4a0c3c72902946)] [])
theorem t89937_ok : checkTreeNode 12 85 11 [1,7,10,6,0,5,4,0,2,0,3] [] [] t89937 = true := by
  decide +kernel
def t89936 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t89936_ok : checkTreeNode 12 85 11 [1,7,0,6,0,5,4,0,2,0,3] [10] [] t89936 = true := by
  decide +kernel
def t89935 : CertTree := (.conflictDup 4 6 9 11)
theorem t89935_ok : checkTreeNode 12 85 11 [1,6,0,0,8,5,4,0,2,10,3] [] [] t89935 = true := by
  decide +kernel
def t89934 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t89934_ok : checkTreeNode 12 85 11 [1,6,0,0,8,5,4,10,2,0,3] [] [] t89934 = true := by
  decide +kernel
def t89933 : CertTree := (.dual 34 [(2,p 0xb96a4972d071683094144a083c718838c2),(1,p 0x5cb5244a1024318818c2)] [])
theorem t89933_ok : checkTreeNode 12 85 11 [1,6,0,10,8,5,4,0,2,0,3] [] [] t89933 = true := by
  decide +kernel
def t89932 : CertTree := (.conflictDup 0 3 4 7)
theorem t89932_ok : checkTreeNode 12 85 11 [1,6,10,0,8,5,4,0,2,0,3] [] [] t89932 = true := by
  decide +kernel
def t89931 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t89931_ok : checkTreeNode 12 85 11 [1,6,0,0,8,5,4,0,2,0,3] [10] [] t89931 = true := by
  decide +kernel
def t89930 : CertTree := (.branch false t126713 [(2,t126714),(4,t126715),(7,t126716)])
theorem t89930_ok : checkTreeNode 12 85 11 [1,6,0,8,0,5,4,0,2,10,3] [] [] t89930 = true := by
  dsimp only [t89930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126713_ok,t126714_ok,t126715_ok,t126716_ok]
  decide +kernel
def t89929 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t89929_ok : checkTreeNode 12 85 11 [1,6,0,8,0,5,4,10,2,0,3] [] [] t89929 = true := by
  decide +kernel
def t89928 : CertTree := (.branch false t126709 [(2,t126710),(7,t126711),(9,t126712)])
theorem t89928_ok : checkTreeNode 12 85 11 [1,6,0,8,10,5,4,0,2,0,3] [] [] t89928 = true := by
  dsimp only [t89928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126709_ok,t126710_ok,t126711_ok,t126712_ok]
  decide +kernel
def t89927 : CertTree := (.branch false t126705 [(4,t126706),(7,t126707),(9,t126708)])
theorem t89927_ok : checkTreeNode 12 85 11 [1,6,10,8,0,5,4,0,2,0,3] [] [] t89927 = true := by
  dsimp only [t89927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126705_ok,t126706_ok,t126707_ok,t126708_ok]
  decide +kernel
def t89926 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t89926_ok : checkTreeNode 12 85 11 [1,6,0,8,0,5,4,0,2,0,3] [10] [] t89926 = true := by
  decide +kernel
def t89925 : CertTree := (.conflictDup 0 3 8 11)
theorem t89925_ok : checkTreeNode 12 85 11 [1,6,8,0,0,5,4,0,2,10,3] [] [] t89925 = true := by
  decide +kernel
def t89924 : CertTree := (.conflictDup 1 3 6 8)
theorem t89924_ok : checkTreeNode 12 85 11 [1,6,8,0,0,5,4,10,2,0,3] [] [] t89924 = true := by
  decide +kernel
def t89923 : CertTree := (.conflictDup 0 3 4 6)
theorem t89923_ok : checkTreeNode 12 85 11 [1,6,8,0,10,5,4,0,2,0,3] [] [] t89923 = true := by
  decide +kernel
def t89922 : CertTree := (.dual 10001 [(714,p 0x172d49264a0e21061e3148),(715,p 0x172d49264a0e21061e2948),(714,p 0xb96a49325071e2948),(357,p 0x5cb524314a)] [])
theorem t89922_ok : checkTreeNode 12 85 11 [1,6,8,10,0,5,4,0,2,0,3] [] [] t89922 = true := by
  decide +kernel
def t89921 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t89921_ok : checkTreeNode 12 85 11 [1,6,8,0,0,5,4,0,2,0,3] [10] [] t89921 = true := by
  decide +kernel
def t54246 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t54246_ok : checkTreeNode 12 85 10 [1,0,6,0,0,0,4,9,2,5,3] [] [] t54246 = true := by
  decide +kernel
def t54245 : CertTree := (.dual 10001 [(185,p 0x5cb41c520c3cf1c83122082),(556,p 0x5cb41c520c3cf1483122082),(185,p 0x5cb41c4a0c3cf1483122082),(2222,p 0xb10840a1082)] [])
theorem t54245_ok : checkTreeNode 12 85 10 [1,0,6,0,0,9,4,0,2,5,3] [] [] t54245 = true := by
  decide +kernel
def t54244 : CertTree := (.advance 8 11 t89941)
theorem t54244_ok : checkTreeNode 12 85 10 [1,0,6,0,9,0,4,0,2,5,3] [] [] t54244 = true := by
  dsimp only [t54244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89941_ok]
  decide +kernel
def t54243 : CertTree := (.dual 9998 [(588,p 0x5cb41c99e394814a3122082),(588,p 0x5ca41c79e294814a3122082),(1471,p 0xf14a50a1082)] [])
theorem t54243_ok : checkTreeNode 12 85 10 [1,0,6,9,0,0,4,0,2,5,3] [] [] t54243 = true := by
  decide +kernel
def t54242 : CertTree := (.conflictDup 0 2 8 11)
theorem t54242_ok : checkTreeNode 12 85 10 [1,9,6,0,0,0,4,0,2,5,3] [] [] t54242 = true := by
  decide +kernel
def t54241 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t54241_ok : checkTreeNode 12 85 10 [1,0,6,0,0,0,4,0,2,5,3] [9] [] t54241 = true := by
  decide +kernel
def t54240 : CertTree := (.branch false t89936 [(2,t89937),(4,t89938),(7,t89939),(9,t89940)])
theorem t54240_ok : checkTreeNode 12 85 10 [1,7,0,6,0,5,4,0,2,0,3] [] [] t54240 = true := by
  dsimp only [t54240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89936_ok,t89937_ok,t89938_ok,t89939_ok,t89940_ok]
  decide +kernel
def t54239 : CertTree := (.branch false t89931 [(2,t89932),(3,t89933),(7,t89934),(9,t89935)])
theorem t54239_ok : checkTreeNode 12 85 10 [1,6,0,0,8,5,4,0,2,0,3] [] [] t54239 = true := by
  dsimp only [t54239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89931_ok,t89932_ok,t89933_ok,t89934_ok,t89935_ok]
  decide +kernel
def t54238 : CertTree := (.branch false t89926 [(2,t89927),(4,t89928),(7,t89929),(9,t89930)])
theorem t54238_ok : checkTreeNode 12 85 10 [1,6,0,8,0,5,4,0,2,0,3] [] [] t54238 = true := by
  dsimp only [t54238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89926_ok,t89927_ok,t89928_ok,t89929_ok,t89930_ok]
  decide +kernel
def t54237 : CertTree := (.branch false t89921 [(3,t89922),(4,t89923),(7,t89924),(9,t89925)])
theorem t54237_ok : checkTreeNode 12 85 10 [1,6,8,0,0,5,4,0,2,0,3] [] [] t54237 = true := by
  dsimp only [t54237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89921_ok,t89922_ok,t89923_ok,t89924_ok,t89925_ok]
  decide +kernel
def t28900 : CertTree := (.branch false t54241 [(1,t54242),(3,t54243),(4,t54244),(5,t54245),(7,t54246)])
theorem t28900_ok : checkTreeNode 12 85 9 [1,0,6,0,0,0,4,0,2,5,3] [] [] t28900 = true := by
  dsimp only [t28900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54241_ok,t54242_ok,t54243_ok,t54244_ok,t54245_ok,t54246_ok]
  decide +kernel
def t28899 : CertTree := (.advance 5 7 t54240)
theorem t28899_ok : checkTreeNode 12 85 9 [1,7,0,6,0,5,4,0,2,0,3] [] [] t28899 = true := by
  dsimp only [t28899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54240_ok]
  decide +kernel
def t28898 : CertTree := (.dual 3335 [(145,p 0x5cb41c5a0c4cd24418820c2),(145,p 0x5ca41c4a0c3c924318818c2),(1884,p 0x59218c6)] [])
theorem t28898_ok : checkTreeNode 12 85 9 [1,6,0,0,0,5,4,0,2,8,3] [] [] t28898 = true := by
  decide +kernel
def t28897 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t28897_ok : checkTreeNode 12 85 9 [1,6,0,0,0,5,4,8,2,0,3] [] [] t28897 = true := by
  decide +kernel
def t28896 : CertTree := (.advance 5 7 t54239)
theorem t28896_ok : checkTreeNode 12 85 9 [1,6,0,0,8,5,4,0,2,0,3] [] [] t28896 = true := by
  dsimp only [t28896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54239_ok]
  decide +kernel
def t28895 : CertTree := (.advance 5 7 t54238)
theorem t28895_ok : checkTreeNode 12 85 9 [1,6,0,8,0,5,4,0,2,0,3] [] [] t28895 = true := by
  dsimp only [t28895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54238_ok]
  decide +kernel
def t28894 : CertTree := (.advance 5 7 t54237)
theorem t28894_ok : checkTreeNode 12 85 9 [1,6,8,0,0,5,4,0,2,0,3] [] [] t28894 = true := by
  dsimp only [t28894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54237_ok]
  decide +kernel
def t28893 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t28893_ok : checkTreeNode 12 85 9 [1,6,0,0,0,5,4,0,2,0,3] [8] [] t28893 = true := by
  decide +kernel
def t14646 : CertTree := (.advance 9 11 t28900)
theorem t14646_ok : checkTreeNode 12 85 8 [1,0,6,0,0,0,4,0,2,5,3] [] [] t14646 = true := by
  dsimp only [t14646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28900_ok]
  decide +kernel
def t14645 : CertTree := (.conflictDup 5 7 8 10)
theorem t14645_ok : checkTreeNode 12 85 8 [1,0,0,6,0,5,4,0,2,7,3] [] [] t14645 = true := by
  decide +kernel
def t14644 : CertTree := (.conflictDup 5 7 7 9)
theorem t14644_ok : checkTreeNode 12 85 8 [1,0,0,6,0,5,4,7,2,0,3] [] [] t14644 = true := by
  decide +kernel
def t14643 : CertTree := (.dual 10006 [(417,p 0x172d492e5a0e2d0616828941079e3882),(1250,p 0x2e5a9244841c38e1882)] [])
theorem t14643_ok : checkTreeNode 12 85 8 [1,0,0,6,7,5,4,0,2,0,3] [] [] t14643 = true := by
  decide +kernel
def t14642 : CertTree := (.dual 10002 [(968,p 0x172d492e520e25061e394818a3122082),(215,p 0x172d492a4a0e21061e394818a3122082),(537,p 0x2e5a9214a50e1882)] [])
theorem t14642_ok : checkTreeNode 12 85 8 [1,0,7,6,0,5,4,0,2,0,3] [] [] t14642 = true := by
  decide +kernel
def t14641 : CertTree := (.advance 0 2 t28899)
theorem t14641_ok : checkTreeNode 12 85 8 [1,7,0,6,0,5,4,0,2,0,3] [] [] t14641 = true := by
  dsimp only [t14641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28899_ok]
  decide +kernel
def t14640 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t14640_ok : checkTreeNode 12 85 8 [1,0,0,6,0,5,4,0,2,0,3] [7] [] t14640 = true := by
  decide +kernel
def t14639 : CertTree := (.conflictDup 5 7 8 10)
theorem t14639_ok : checkTreeNode 12 85 8 [1,0,6,0,0,5,4,0,2,7,3] [] [] t14639 = true := by
  decide +kernel
def t14638 : CertTree := (.conflictDup 5 7 7 9)
theorem t14638_ok : checkTreeNode 12 85 8 [1,0,6,0,0,5,4,7,2,0,3] [] [] t14638 = true := by
  decide +kernel
def t14637 : CertTree := (.dual 10004 [(192,p 0x172d492e5a0e2d0616828f1c831a3082),(193,p 0x172d492e5a0e250612828f1c831a3082),(1538,p 0x5cb524990838b10830e1882)] [])
theorem t14637_ok : checkTreeNode 12 85 8 [1,0,6,0,7,5,4,0,2,0,3] [] [] t14637 = true := by
  decide +kernel
def t14636 : CertTree := (.dual 10002 [(968,p 0x172d492e520e25061e394818a3122082),(215,p 0x172d492a4a0e21061e394818a3122082),(537,p 0x2e5a9214a50e1882)] [])
theorem t14636_ok : checkTreeNode 12 85 8 [1,0,6,7,0,5,4,0,2,0,3] [] [] t14636 = true := by
  decide +kernel
def t14635 : CertTree := (.dual 16 [(1,p 0x172d49264a0e25061e68a41842082102),(1,p 0x172d49264a0e21061e58841842082102),(1,p 0x2e5a924c841c7922106),(1,p 0xb96a4894207922106)] [])
theorem t14635_ok : checkTreeNode 12 85 8 [1,7,6,0,0,5,4,0,2,0,3] [] [] t14635 = true := by
  decide +kernel
def t14634 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t14634_ok : checkTreeNode 12 85 8 [1,0,6,0,0,5,4,0,2,0,3] [7] [] t14634 = true := by
  decide +kernel
def t14633 : CertTree := (.branch false t28893 [(2,t28894),(3,t28895),(4,t28896),(7,t28897),(9,t28898)])
theorem t14633_ok : checkTreeNode 12 85 8 [1,6,0,0,0,5,4,0,2,0,3] [] [] t14633 = true := by
  dsimp only [t14633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28893_ok,t28894_ok,t28895_ok,t28896_ok,t28897_ok,t28898_ok]
  decide +kernel
def t6836 : CertTree := (.conflictDup 7 9 9 11)
theorem t6836_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,4,6,2,5,3] [] [] t6836 = true := by
  decide +kernel
def t6835 : CertTree := (.conflictDup 5 7 8 11)
theorem t6835_ok : checkTreeNode 12 85 7 [1,0,0,0,0,6,4,0,2,5,3] [] [] t6835 = true := by
  decide +kernel
def t6834 : CertTree := (.dual 50 [(1,p 0xb96839524c51e7962882),(1,p 0xb9683911cc51e5922082),(4,p 0xb94838f1cc51a58e1882),(10,p 0x18c61238a1082),(2,p 0x18c6)] [])
theorem t6834_ok : checkTreeNode 12 85 7 [1,0,0,0,6,0,4,0,2,5,3] [] [] t6834 = true := by
  decide +kernel
def t6833 : CertTree := (.dual 10000 [(1111,p 0xb9683913c72905922082),(556,p 0xf2c529048a1082),(1111,p 0x34529438a1082)] [])
theorem t6833_ok : checkTreeNode 12 85 7 [1,0,0,6,0,0,4,0,2,5,3] [] [] t6833 = true := by
  decide +kernel
def t6832 : CertTree := (.advance 8 10 t14646)
theorem t6832_ok : checkTreeNode 12 85 7 [1,0,6,0,0,0,4,0,2,5,3] [] [] t6832 = true := by
  dsimp only [t6832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14646_ok]
  decide +kernel
def t6831 : CertTree := (.conflictDup 0 2 8 10)
theorem t6831_ok : checkTreeNode 12 85 7 [1,6,0,0,0,0,4,0,2,5,3] [] [] t6831 = true := by
  decide +kernel
def t6830 : CertTree := (.dual 48 [(2,p 0x172d072689e6962882),(1,p 0x1725072279a5922082),(2,p 0x1721072279a4922082),(3,p 0x1121071e69638e1882),(1,p 0x421034b10840a1082)] [])
theorem t6830_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,4,0,2,5,3] [6] [] t6830 = true := by
  decide +kernel
def t6829 : CertTree := (.conflictDup 5 7 9 11)
theorem t6829_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,4,0,2,6,3] [] [] t6829 = true := by
  decide +kernel
def t6828 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c89e6962882),(1,p 0xb96a48b52079a5922082),(2,p 0xb96a48b52079a4922082),(3,p 0x5cb52469638e1882),(1,p 0x16a50b10840a1082)] [])
theorem t6828_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,4,6,2,0,3] [] [] t6828 = true := by
  decide +kernel
def t6827 : CertTree := (.dual 10006 [(417,p 0x2e5a925cb41c5a0c2d052679e3882),(1250,p 0x2e5a9225081638e1882)] [])
theorem t6827_ok : checkTreeNode 12 85 7 [1,0,0,0,6,5,4,0,2,0,3] [] [] t6827 = true := by
  decide +kernel
def t6826 : CertTree := (.branch false t14640 [(1,t14641),(2,t14642),(4,t14643),(7,t14644),(9,t14645)])
theorem t6826_ok : checkTreeNode 12 85 7 [1,0,0,6,0,5,4,0,2,0,3] [] [] t6826 = true := by
  dsimp only [t6826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14640_ok,t14641_ok,t14642_ok,t14643_ok,t14644_ok,t14645_ok]
  decide +kernel
def t6825 : CertTree := (.branch false t14634 [(1,t14635),(3,t14636),(4,t14637),(7,t14638),(9,t14639)])
theorem t6825_ok : checkTreeNode 12 85 7 [1,0,6,0,0,5,4,0,2,0,3] [] [] t6825 = true := by
  dsimp only [t6825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14634_ok,t14635_ok,t14636_ok,t14637_ok,t14638_ok,t14639_ok]
  decide +kernel
def t6824 : CertTree := (.advance 0 2 t14633)
theorem t6824_ok : checkTreeNode 12 85 7 [1,6,0,0,0,5,4,0,2,0,3] [] [] t6824 = true := by
  dsimp only [t6824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14633_ok]
  decide +kernel
def t6823 : CertTree := (.dual 48 [(2,p 0x5cb524b96838941889e6962882),(1,p 0x5cb524b92838841879a5922082),(2,p 0x5cb524b90838841879a4922082),(3,p 0x2e5a9244841c69638e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t6823_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,4,0,2,0,3] [6] [] t6823 = true := by
  decide +kernel
def t2614 : CertTree := (.dual 9999 [(312,p 0x2ebaa89e394818a3162882),(626,p 0x2eba689e314814a3122082),(624,p 0x2eaa289a314814a3122082),(625,p 0x1e318c),(626,p 0x39ce)] [])
theorem t2614_ok : checkTreeNode 12 85 6 [1,0,3,5,0,0,0,0,0,2,4] [] [] t2614 = true := by
  decide +kernel
def t2613 : CertTree := (.conflictDup 0 2 9 11)
theorem t2613_ok : checkTreeNode 12 85 6 [1,5,3,0,0,0,0,0,0,2,4] [] [] t2613 = true := by
  decide +kernel
def t2612 : CertTree := (.dual 48 [(2,p 0x5d75d344f1883162882),(1,p 0x5d74d13cd1483122082),(2,p 0x5d74513cd1083122082),(3,p 0x174513cd14840e1882),(1,p 0x44f34b10840a1082)] [])
theorem t2612_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,0,0,0,2,4] [5] [] t2612 = true := by
  decide +kernel
def t2578 : CertTree := (.dual 10002 [(488,p 0x172d6a16b4975513cd2c418820c2),(244,p 0x172d6a16b49544f3cd24418820c2),(244,p 0x172d6a16b49544f34b24418820c2),(975,p 0x172d6a16b49544f34b1c318818c2),(244,p 0x172d6a16b4913cf34b1c318818c2),(1464,p 0x172d6a1e6962108)] [])
theorem t2578_ok : checkTreeNode 12 85 6 [1,3,0,0,0,0,0,0,5,2,0] [] [] t2578 = true := by
  decide +kernel
def t2572 : CertTree := (.dual 10000 [(806,p 0x172d6a2eba689e68a41842082102),(162,p 0x172d6a2eaa279a58841842082102),(80,p 0x5cb5a8baa89e6962106),(162,p 0x5cb5a8ba289e6962106),(484,p 0x172d6a2e8a279a2908),(241,p 0x172d6a2e8a279a2108),(162,p 0x172d6a2e89e7962108),(1451,p 0x5cb5a889e6962108)] [])
theorem t2572_ok : checkTreeNode 12 85 6 [1,3,5,0,0,0,0,0,0,2,0] [] [] t2572 = true := by
  decide +kernel
def t2571 : CertTree := (.dual 48 [(2,p 0x2e5ad45d75d344f34518828c2),(1,p 0x2e5ad45d74d13cd2c418820c2),(2,p 0x2e5ad45d74513cd24418820c2),(3,p 0x2e5ad45d144f34b1c318818c2),(1,p 0x5cb5a889e6962108),(15,p 0x5ad6)] [])
theorem t2571_ok : checkTreeNode 12 85 6 [1,3,0,0,0,0,0,0,0,2,0] [5] [] t2571 = true := by
  decide +kernel
def t2562 : CertTree := (.branch false t6830 [(1,t6831),(2,t6832),(3,t6833),(4,t6834),(5,t6835),(7,t6836)])
theorem t2562_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,4,0,2,5,3] [] [] t2562 = true := by
  dsimp only [t2562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6830_ok,t6831_ok,t6832_ok,t6833_ok,t6834_ok,t6835_ok,t6836_ok]
  decide +kernel
def t2561 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d472689e6962882),(1,p 0x2e5a922d482279a5922082),(2,p 0x2e5a922d482279a4922082),(3,p 0x172d491e69638e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t2561_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,4,5,2,0,3] [] [] t2561 = true := by
  decide +kernel
def t2560 : CertTree := (.branch false t6823 [(1,t6824),(2,t6825),(3,t6826),(4,t6827),(7,t6828),(9,t6829)])
theorem t2560_ok : checkTreeNode 12 85 6 [1,0,0,0,0,5,4,0,2,0,3] [] [] t2560 = true := by
  dsimp only [t2560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6823_ok,t6824_ok,t6825_ok,t6826_ok,t6827_ok,t6828_ok,t6829_ok]
  decide +kernel
end Pure12L85
