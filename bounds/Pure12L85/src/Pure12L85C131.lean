import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t117589 : CertTree := (.dual 10 [(1,p 0x1120e61a58a41842082102),(2,p 0x4473986922106),(2,p 0x294a)] [])
theorem t117589_ok : checkTreeNode 12 85 11 [2,7,4,0,0,1,0,6,10,5,3] [] [] t117589 = true := by
  decide +kernel
def t117588 : CertTree := (.conflictDup 1 3 5 7)
theorem t117588_ok : checkTreeNode 12 85 11 [2,7,4,0,0,1,10,6,0,5,3] [] [] t117588 = true := by
  decide +kernel
def t117587 : CertTree := (.conflictDup 1 3 4 6)
theorem t117587_ok : checkTreeNode 12 85 11 [2,7,4,0,10,1,0,6,0,5,3] [] [] t117587 = true := by
  decide +kernel
def t117586 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t117586_ok : checkTreeNode 12 85 11 [2,7,4,10,0,1,0,6,0,5,3] [] [] t117586 = true := by
  decide +kernel
def t117585 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t117585_ok : checkTreeNode 12 85 11 [2,7,4,0,0,1,0,6,0,5,3] [10] [] t117585 = true := by
  decide +kernel
def t78705 : CertTree := (.branch false t117585 [(3,t117586),(4,t117587),(6,t117588),(8,t117589)])
theorem t78705_ok : checkTreeNode 12 85 10 [2,7,4,0,0,1,0,6,0,5,3] [] [] t78705 = true := by
  dsimp only [t78705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117585_ok,t117586_ok,t117587_ok,t117588_ok,t117589_ok]
  decide +kernel
def t78704 : CertTree := (.dual 10002 [(1429,p 0x5d120e60e728d18830e1882),(357,p 0x4cf1ce60e728910830e1882),(357,p 0x113c739839ca10840e1882),(357,p 0x89e39cc10840e1882)] [])
theorem t78704_ok : checkTreeNode 12 85 10 [2,0,4,0,6,1,0,0,9,5,3] [] [] t78704 = true := by
  decide +kernel
def t78703 : CertTree := (.dual 6 [(1,p 0xb96941120e610728d18830e1882)] [])
theorem t78703_ok : checkTreeNode 12 85 10 [2,0,4,0,6,1,0,9,0,5,3] [] [] t78703 = true := by
  decide +kernel
def t78702 : CertTree := (.dual 9999 [(476,p 0xbae5a0e2d061682911c831e3082),(159,p 0x2e890838d14830e1882),(794,p 0xba2420e14840e1882)] [])
theorem t78702_ok : checkTreeNode 12 85 10 [2,0,4,0,6,1,9,0,0,5,3] [] [] t78702 = true := by
  decide +kernel
def t78701 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t78701_ok : checkTreeNode 12 85 10 [2,0,4,9,6,1,0,0,0,5,3] [] [] t78701 = true := by
  decide +kernel
def t78700 : CertTree := (.dual 10 [(1,p 0xbae890730839468c41842082102),(2,p 0x5513c73982108)] [])
theorem t78700_ok : checkTreeNode 12 85 10 [2,9,4,0,6,1,0,0,0,5,3] [] [] t78700 = true := by
  decide +kernel
def t78699 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t78699_ok : checkTreeNode 12 85 10 [2,0,4,0,6,1,0,0,0,5,3] [9] [] t78699 = true := by
  decide +kernel
def t42834 : CertTree := (.advance 0 2 t78705)
theorem t42834_ok : checkTreeNode 12 85 9 [2,7,4,0,0,1,0,6,0,5,3] [] [] t42834 = true := by
  dsimp only [t42834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78705_ok]
  decide +kernel
def t42833 : CertTree := (.branch false t78699 [(1,t78700),(3,t78701),(6,t78702),(7,t78703),(8,t78704)])
theorem t42833_ok : checkTreeNode 12 85 9 [2,0,4,0,6,1,0,0,0,5,3] [] [] t42833 = true := by
  dsimp only [t42833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78699_ok,t78700_ok,t78701_ok,t78702_ok,t78703_ok,t78704_ok]
  decide +kernel
def t42832 : CertTree := (.dual 10003 [(455,p 0x5d528e612728f1c831a3082),(454,p 0x5d120e60e728d18830e1882),(909,p 0x99e39cc10840e1882)] [])
theorem t42832_ok : checkTreeNode 12 85 9 [2,0,4,0,5,1,0,0,8,7,3] [] [] t42832 = true := by
  decide +kernel
def t42831 : CertTree := (.dual 6 [(1,p 0xb96941120e610728d18830e1882)] [])
theorem t42831_ok : checkTreeNode 12 85 9 [2,0,4,0,5,1,0,8,0,7,3] [] [] t42831 = true := by
  decide +kernel
def t42830 : CertTree := (.dual 41 [(2,p 0xbae5a0e2d061682931c831e3082),(1,p 0xba2420e18840e1882),(1,p 0xba2420e14840e1882),(1,p 0x2e421014840a1082)] [])
theorem t42830_ok : checkTreeNode 12 85 9 [2,0,4,0,5,1,8,0,0,7,3] [] [] t42830 = true := by
  decide +kernel
def t42829 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t42829_ok : checkTreeNode 12 85 9 [2,0,4,8,5,1,0,0,0,7,3] [] [] t42829 = true := by
  decide +kernel
def t42828 : CertTree := (.conflictDup 0 2 9 11)
theorem t42828_ok : checkTreeNode 12 85 9 [2,8,4,0,5,1,0,0,0,7,3] [] [] t42828 = true := by
  decide +kernel
def t42827 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t42827_ok : checkTreeNode 12 85 9 [2,0,4,0,5,1,0,0,0,7,3] [8] [] t42827 = true := by
  decide +kernel
def t21483 : CertTree := (.dual 10000 [(294,p 0x2e59cc44f1c83162882),(588,p 0x2641cc3cd1883121882),(1177,p 0x1e39cc34910830e1882)] [])
theorem t21483_ok : checkTreeNode 12 85 8 [2,0,4,0,0,1,0,6,7,5,3] [] [] t21483 = true := by
  decide +kernel
def t21482 : CertTree := (.conflictDup 5 7 9 11)
theorem t21482_ok : checkTreeNode 12 85 8 [2,0,4,0,0,1,7,6,0,5,3] [] [] t21482 = true := by
  decide +kernel
def t21481 : CertTree := (.conflictDup 4 6 9 11)
theorem t21481_ok : checkTreeNode 12 85 8 [2,0,4,0,7,1,0,6,0,5,3] [] [] t21481 = true := by
  decide +kernel
def t21480 : CertTree := (.dual 10000 [(172,p 0xb9694172ce622414820a31a3082),(345,p 0xb96941320e61e314818a3122082),(345,p 0xb96941320e61e314814a3122082),(345,p 0xb96941120e61e314814a3122082),(345,p 0x1525282241cc18a5122082)] [])
theorem t21480_ok : checkTreeNode 12 85 8 [2,0,4,7,0,1,0,6,0,5,3] [] [] t21480 = true := by
  decide +kernel
def t21479 : CertTree := (.advance 9 11 t42834)
theorem t21479_ok : checkTreeNode 12 85 8 [2,7,4,0,0,1,0,6,0,5,3] [] [] t21479 = true := by
  dsimp only [t21479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42834_ok]
  decide +kernel
def t21478 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t21478_ok : checkTreeNode 12 85 8 [2,0,4,0,0,1,0,6,0,5,3] [7] [] t21478 = true := by
  decide +kernel
def t21477 : CertTree := (.advance 9 11 t42833)
theorem t21477_ok : checkTreeNode 12 85 8 [2,0,4,0,6,1,0,0,0,5,3] [] [] t21477 = true := by
  dsimp only [t21477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42833_ok]
  decide +kernel
def t21476 : CertTree := (.dual 10000 [(294,p 0x2e59cc44f1c83162882),(588,p 0x2641cc3cd1883121882),(1177,p 0x1e39cc34910830e1882)] [])
theorem t21476_ok : checkTreeNode 12 85 8 [2,0,4,0,0,1,0,5,7,6,3] [] [] t21476 = true := by
  decide +kernel
def t21475 : CertTree := (.dual 10000 [(588,p 0xb96940b49c5a4c44f1c831a2882),(588,p 0x5a5234910830e1882),(589,p 0x525234910830e1882)] [])
theorem t21475_ok : checkTreeNode 12 85 8 [2,0,4,0,0,1,7,5,0,6,3] [] [] t21475 = true := by
  decide +kernel
def t21474 : CertTree := (.dual 8 [(1,p 0xb96941324e610728d1883122082),(1,p 0xa1082)] [])
theorem t21474_ok : checkTreeNode 12 85 8 [2,0,4,0,7,1,0,5,0,6,3] [] [] t21474 = true := by
  decide +kernel
def t21473 : CertTree := (.dual 4998 [(104,p 0xb9694172ce622414820a31e3882),(625,p 0x5cb4a0890730f18a4122082)] [])
theorem t21473_ok : checkTreeNode 12 85 8 [2,0,4,7,0,1,0,5,0,6,3] [] [] t21473 = true := by
  decide +kernel
def t21472 : CertTree := (.conflictDup 0 2 9 11)
theorem t21472_ok : checkTreeNode 12 85 8 [2,7,4,0,0,1,0,5,0,6,3] [] [] t21472 = true := by
  decide +kernel
def t21471 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t21471_ok : checkTreeNode 12 85 8 [2,0,4,0,0,1,0,5,0,6,3] [7] [] t21471 = true := by
  decide +kernel
def t21470 : CertTree := (.conflictDup 1 3 9 11)
theorem t21470_ok : checkTreeNode 12 85 8 [2,6,4,0,0,1,0,5,0,7,3] [] [] t21470 = true := by
  decide +kernel
def t21469 : CertTree := (.conflictDup 0 3 7 9)
theorem t21469_ok : checkTreeNode 12 85 8 [2,6,4,0,0,1,0,5,7,0,3] [] [] t21469 = true := by
  decide +kernel
def t21468 : CertTree := (.conflictDup 0 3 6 8)
theorem t21468_ok : checkTreeNode 12 85 8 [2,6,4,0,0,1,7,5,0,0,3] [] [] t21468 = true := by
  decide +kernel
def t21467 : CertTree := (.conflictDup 0 2 4 6)
theorem t21467_ok : checkTreeNode 12 85 8 [2,6,4,0,7,1,0,5,0,0,3] [] [] t21467 = true := by
  decide +kernel
def t21466 : CertTree := (.dual 10001 [(909,p 0x5d72d282641cc3c62902946),(455,p 0x2eb92941120e61a3148),(454,p 0xb9694911ce61a2948),(455,p 0xb9294911ce61a2948)] [])
theorem t21466_ok : checkTreeNode 12 85 8 [2,6,4,7,0,1,0,5,0,0,3] [] [] t21466 = true := by
  decide +kernel
def t21465 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t21465_ok : checkTreeNode 12 85 8 [2,6,4,0,0,1,0,5,0,0,3] [7] [] t21465 = true := by
  decide +kernel
def t21464 : CertTree := (.branch false t42827 [(1,t42828),(3,t42829),(6,t42830),(7,t42831),(8,t42832)])
theorem t21464_ok : checkTreeNode 12 85 8 [2,0,4,0,5,1,0,0,0,7,3] [] [] t21464 = true := by
  dsimp only [t21464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42827_ok,t42828_ok,t42829_ok,t42830_ok,t42831_ok,t42832_ok]
  decide +kernel
def t21463 : CertTree := (.dual 10001 [(222,p 0x2e5a925d324e610728f1c831a3082),(445,p 0x2e5a925d324e610728d1883122082),(444,p 0x2e5a925d120e60e728d18830e1882),(667,p 0xb96a4933c739839ca10840e1882),(666,p 0xa5281084)] [])
theorem t21463_ok : checkTreeNode 12 85 8 [2,0,4,0,5,1,0,0,7,0,3] [] [] t21463 = true := by
  decide +kernel
def t21462 : CertTree := (.dual 10005 [(276,p 0x2eb9694172ce616728f1c831a3082),(345,p 0x2eb96941324e610728f18831a3082),(276,p 0x2eb96941324e610728d18830e1882),(896,p 0x1725290e1082)] [])
theorem t21462_ok : checkTreeNode 12 85 8 [2,0,4,0,5,1,0,7,0,0,3] [] [] t21462 = true := by
  decide +kernel
def t21461 : CertTree := (.dual 9998 [(294,p 0x2ebae5a0e29061482911c831a3082),(294,p 0x2ebae520e250612828f18831a3082),(294,p 0x2eba6420e18840e1882),(294,p 0xbae4a1018840e1882),(883,p 0x5d321080a1082),(882,p 0x5294)] [])
theorem t21461_ok : checkTreeNode 12 85 8 [2,0,4,0,5,1,7,0,0,0,3] [] [] t21461 = true := by
  decide +kernel
def t21460 : CertTree := (.dual 48 [(2,p 0x175d75c939841ca1ce4162882),(1,p 0xbaeba641cc1ce5122082),(2,p 0xbaeba241cc1ce5122082),(3,p 0x5d74511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t21460_ok : checkTreeNode 12 85 8 [2,0,4,7,5,1,0,0,0,0,3] [] [] t21460 = true := by
  decide +kernel
def t21459 : CertTree := (.dual 40 [(1,p 0x2ebaeb96730a39478e41862083102),(1,p 0x2ebae992730839478e41862083102),(1,p 0x2ebae992730839468c41862083102),(3,p 0xbaa89e39cc),(4,p 0xba64210)] [])
theorem t21459_ok : checkTreeNode 12 85 8 [2,7,4,0,5,1,0,0,0,0,3] [] [] t21459 = true := by
  decide +kernel
def t21458 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f1883162882),(1,p 0x5d75d320e60e728d1483122082),(2,p 0x5d75d120e60e728d1083122082),(3,p 0xbae8a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t21458_ok : checkTreeNode 12 85 8 [2,0,4,0,5,1,0,0,0,0,3] [7] [] t21458 = true := by
  decide +kernel
def t10334 : CertTree := (.dual 10003 [(303,p 0xbae59cc4cf1c831a3082),(152,p 0xbaa49cc44d1883122082),(303,p 0xba641cc3cd1883122082),(1060,p 0x99e39cc34910830e1882)] [])
theorem t10334_ok : checkTreeNode 12 85 7 [2,0,4,0,0,1,0,0,6,5,3] [] [] t10334 = true := by
  decide +kernel
def t10333 : CertTree := (.branch false t21478 [(1,t21479),(3,t21480),(4,t21481),(6,t21482),(8,t21483)])
theorem t10333_ok : checkTreeNode 12 85 7 [2,0,4,0,0,1,0,6,0,5,3] [] [] t10333 = true := by
  dsimp only [t10333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21478_ok,t21479_ok,t21480_ok,t21481_ok,t21482_ok,t21483_ok]
  decide +kernel
def t10332 : CertTree := (.dual 9998 [(526,p 0x175cb41c5a0c44f1c831a3082),(527,p 0x1744841c420c3c910830e1882),(526,p 0x1744841c420c34910830e1882),(526,p 0x1294842101084)] [])
theorem t10332_ok : checkTreeNode 12 85 7 [2,0,4,0,0,1,6,0,0,5,3] [] [] t10332 = true := by
  decide +kernel
def t10331 : CertTree := (.advance 4 6 t21477)
theorem t10331_ok : checkTreeNode 12 85 7 [2,0,4,0,6,1,0,0,0,5,3] [] [] t10331 = true := by
  dsimp only [t10331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21477_ok]
  decide +kernel
def t10330 : CertTree := (.dual 10003 [(323,p 0x175d72ce62239481ca31a3082),(322,p 0x175d120e61e314818a3122082),(323,p 0xbae890730f18a4122082),(322,p 0xbaa890730f18a4122082),(323,p 0x1544f1ce60e1082)] [])
theorem t10330_ok : checkTreeNode 12 85 7 [2,0,4,6,0,1,0,0,0,5,3] [] [] t10330 = true := by
  decide +kernel
def t10329 : CertTree := (.conflictDup 0 2 9 11)
theorem t10329_ok : checkTreeNode 12 85 7 [2,6,4,0,0,1,0,0,0,5,3] [] [] t10329 = true := by
  decide +kernel
def t10328 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t10328_ok : checkTreeNode 12 85 7 [2,0,4,0,0,1,0,0,0,5,3] [6] [] t10328 = true := by
  decide +kernel
def t10327 : CertTree := (.branch false t21471 [(1,t21472),(3,t21473),(4,t21474),(6,t21475),(8,t21476)])
theorem t10327_ok : checkTreeNode 12 85 7 [2,0,4,0,0,1,0,5,0,6,3] [] [] t10327 = true := by
  dsimp only [t10327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21471_ok,t21472_ok,t21473_ok,t21474_ok,t21475_ok,t21476_ok]
  decide +kernel
def t10326 : CertTree := (.dual 10002 [(625,p 0x2e5a922d482649cc44d1883122082),(625,p 0x2e5a922d482641cc3cd1483122082),(313,p 0x2e5a922d482241cc34910830e1882),(312,p 0x5a9418a50e1882)] [])
theorem t10326_ok : checkTreeNode 12 85 7 [2,0,4,0,0,1,0,5,6,0,3] [] [] t10326 = true := by
  decide +kernel
def t10325 : CertTree := (.dual 10000 [(714,p 0x2eb96940b49c4a4c44f1883162882),(953,p 0xbaa4a5034910830e1882),(238,p 0x16a50b10840a1082)] [])
theorem t10325_ok : checkTreeNode 12 85 7 [2,0,4,0,0,1,6,5,0,0,3] [] [] t10325 = true := by
  decide +kernel
def t10324 : CertTree := (.dual 9999 [(222,p 0x2eb96941320e610728d1883162882),(1111,p 0x2eb96941320e610728d1883121882),(667,p 0x2e4a521ce70e1882)] [])
theorem t10324_ok : checkTreeNode 12 85 7 [2,0,4,0,6,1,0,5,0,0,3] [] [] t10324 = true := by
  decide +kernel
def t10323 : CertTree := (.dual 9999 [(71,p 0x2eb9694172ce622414820a3223882),(61,p 0x2eb96941320e62241481ca31a3082),(1167,p 0x2eb96941320e61e314814a3122082),(61,p 0x2eb96941120e61e314814a3122082),(183,p 0x1725292241cc18a5122082)] [])
theorem t10323_ok : checkTreeNode 12 85 7 [2,0,4,6,0,1,0,5,0,0,3] [] [] t10323 = true := by
  decide +kernel
def t10322 : CertTree := (.branch false t21465 [(3,t21466),(4,t21467),(6,t21468),(8,t21469),(9,t21470)])
theorem t10322_ok : checkTreeNode 12 85 7 [2,6,4,0,0,1,0,5,0,0,3] [] [] t10322 = true := by
  dsimp only [t10322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21465_ok,t21466_ok,t21467_ok,t21468_ok,t21469_ok,t21470_ok]
  decide +kernel
def t10321 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f1883162882),(1,p 0x5d72d282641cc3cd1483122082),(2,p 0x5d72d282241cc3cd1083122082),(3,p 0x5cb4a488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t10321_ok : checkTreeNode 12 85 7 [2,0,4,0,0,1,0,5,0,0,3] [6] [] t10321 = true := by
  decide +kernel
def t10320 : CertTree := (.branch false t21458 [(1,t21459),(3,t21460),(6,t21461),(7,t21462),(8,t21463),(9,t21464)])
theorem t10320_ok : checkTreeNode 12 85 7 [2,0,4,0,5,1,0,0,0,0,3] [] [] t10320 = true := by
  dsimp only [t10320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21458_ok,t21459_ok,t21460_ok,t21461_ok,t21462_ok,t21463_ok,t21464_ok]
  decide +kernel
def t4209 : CertTree := (.branch false t10328 [(1,t10329),(3,t10330),(4,t10331),(6,t10332),(7,t10333),(8,t10334)])
theorem t4209_ok : checkTreeNode 12 85 6 [2,0,4,0,0,1,0,0,0,5,3] [] [] t4209 = true := by
  dsimp only [t4209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10328_ok,t10329_ok,t10330_ok,t10331_ok,t10332_ok,t10333_ok,t10334_ok]
  decide +kernel
def t4208 : CertTree := (.dual 10006 [(26,p 0x5cb524bae59cc5cf1c831e3082),(25,p 0x5cb524bae59cc4cf1c831e3082),(26,p 0x5cb524bae59cc4cf1c831a3082),(969,p 0x5cb524ba649cc3cd1883122082),(281,p 0x5cb52499e39cc3c910830e1882),(280,p 0x5cb52489e39cc34910830e1882),(281,p 0x5cb52489e39cc18a50e1882)] [])
theorem t4208_ok : checkTreeNode 12 85 6 [2,0,4,0,0,1,0,0,5,0,3] [] [] t4208 = true := by
  decide +kernel
def t4207 : CertTree := (.branch false t10321 [(1,t10322),(3,t10323),(4,t10324),(6,t10325),(8,t10326),(9,t10327)])
theorem t4207_ok : checkTreeNode 12 85 6 [2,0,4,0,0,1,0,5,0,0,3] [] [] t4207 = true := by
  dsimp only [t4207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10321_ok,t10322_ok,t10323_ok,t10324_ok,t10325_ok,t10326_ok,t10327_ok]
  decide +kernel
def t4206 : CertTree := (.dual 10000 [(588,p 0x5d75cb41c5a0c44f1c831a2882),(588,p 0x2eba2420e34910830e1882),(589,p 0x2eaa2420e34910830e1882)] [])
theorem t4206_ok : checkTreeNode 12 85 6 [2,0,4,0,0,1,5,0,0,0,3] [] [] t4206 = true := by
  decide +kernel
def t4205 : CertTree := (.advance 4 6 t10320)
theorem t4205_ok : checkTreeNode 12 85 6 [2,0,4,0,5,1,0,0,0,0,3] [] [] t4205 = true := by
  dsimp only [t4205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10320_ok]
  decide +kernel
def t4204 : CertTree := (.dual 10002 [(417,p 0x5d75d320e61e314818a3122082),(416,p 0x5d75d320e61e314814a3122082),(417,p 0x5d755320e61e314814a3122082),(417,p 0x5d74d120e61a314814a3122082),(625,p 0xb52839ce)] [])
theorem t4204_ok : checkTreeNode 12 85 6 [2,0,4,5,0,1,0,0,0,0,3] [] [] t4204 = true := by
  decide +kernel
def t4203 : CertTree := (.dual 2 [(1,p 0x174d33c73986922106)] [])
theorem t4203_ok : checkTreeNode 12 85 6 [2,5,4,0,0,1,0,0,0,0,3] [] [] t4203 = true := by
  decide +kernel
def t4202 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f1883162882),(1,p 0xbaeba641cc3cd1483122082),(2,p 0xbaeba241cc3cd1083122082),(3,p 0x2eba288e730d14840e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t4202_ok : checkTreeNode 12 85 6 [2,0,4,0,0,1,0,0,0,0,3] [5] [] t4202 = true := by
  decide +kernel
def t1477 : CertTree := (.branch false t4202 [(1,t4203),(3,t4204),(4,t4205),(6,t4206),(7,t4207),(8,t4208),(9,t4209)])
theorem t1477_ok : checkTreeNode 12 85 5 [2,0,4,0,0,1,0,0,0,0,3] [] [] t1477 = true := by
  dsimp only [t1477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4202_ok,t4203_ok,t4204_ok,t4205_ok,t4206_ok,t4207_ok,t4208_ok,t4209_ok]
  decide +kernel
end Pure12L85
