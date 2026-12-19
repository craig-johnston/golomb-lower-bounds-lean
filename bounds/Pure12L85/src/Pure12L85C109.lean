import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210867 : CertTree := (.conflictDup 0 4 7 11)
theorem t210867_ok : checkTreeNode 12 85 17 [3,8,1,16,10,4,13,6,15,5,2] [] [] t210867 = true := by
  decide +kernel
def t210866 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210866_ok : checkTreeNode 12 85 17 [3,8,1,0,10,4,13,6,15,5,2] [16] [] t210866 = true := by
  decide +kernel
def t210129 : CertTree := (.branch false t210866 [(3,t210867)])
theorem t210129_ok : checkTreeNode 12 85 16 [3,8,1,0,10,4,13,6,15,5,2] [] [] t210129 = true := by
  dsimp only [t210129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210866_ok,t210867_ok]
  decide +kernel
def t210128 : CertTree := (.conflictDup 0 4 4 7)
theorem t210128_ok : checkTreeNode 12 85 16 [3,8,1,15,10,4,13,6,0,5,2] [] [] t210128 = true := by
  decide +kernel
def t210127 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210127_ok : checkTreeNode 12 85 16 [3,8,1,0,10,4,13,6,0,5,2] [15] [] t210127 = true := by
  decide +kernel
def t207696 : CertTree := (.branch false t210127 [(3,t210128),(8,t210129)])
theorem t207696_ok : checkTreeNode 12 85 15 [3,8,1,0,10,4,13,6,0,5,2] [] [] t207696 = true := by
  dsimp only [t207696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210127_ok,t210128_ok,t210129_ok]
  decide +kernel
def t200888 : CertTree := (.dual 9999 [(714,p 0x890730739468c41842082102),(2143,p 0x111ce6122106)] [])
theorem t200888_ok : checkTreeNode 12 85 14 [3,8,1,0,10,4,0,6,13,5,2] [] [] t200888 = true := by
  decide +kernel
def t200887 : CertTree := (.advance 4 6 t207696)
theorem t200887_ok : checkTreeNode 12 85 14 [3,8,1,0,10,4,13,6,0,5,2] [] [] t200887 = true := by
  dsimp only [t200887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207696_ok]
  decide +kernel
def t200886 : CertTree := (.conflictDup 2 4 4 6)
theorem t200886_ok : checkTreeNode 12 85 14 [3,8,1,13,10,4,0,6,0,5,2] [] [] t200886 = true := by
  decide +kernel
def t200885 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t200885_ok : checkTreeNode 12 85 14 [3,8,1,0,10,4,0,6,0,5,2] [13] [] t200885 = true := by
  decide +kernel
def t184975 : CertTree := (.branch false t200885 [(3,t200886),(6,t200887),(8,t200888)])
theorem t184975_ok : checkTreeNode 12 85 13 [3,8,1,0,10,4,0,6,0,5,2] [] [] t184975 = true := by
  dsimp only [t184975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200885_ok,t200886_ok,t200887_ok,t200888_ok]
  decide +kernel
def t155811 : CertTree := (.advance 0 3 t184975)
theorem t155811_ok : checkTreeNode 12 85 12 [3,8,1,0,10,4,0,6,0,5,2] [] [] t155811 = true := by
  dsimp only [t155811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184975_ok]
  decide +kernel
def t115772 : CertTree := (.dual 10 [(1,p 0x1120e61a58a41842082102),(2,p 0x4473986922106),(2,p 0x294a)] [])
theorem t115772_ok : checkTreeNode 12 85 11 [3,8,1,0,0,4,0,6,10,5,2] [] [] t115772 = true := by
  decide +kernel
def t115771 : CertTree := (.dual 10001 [(1667,p 0x5c94a06922106),(3333,p 0x94a46922106)] [])
theorem t115771_ok : checkTreeNode 12 85 11 [3,8,1,0,0,4,10,6,0,5,2] [] [] t115771 = true := by
  decide +kernel
def t115770 : CertTree := (.advance 0 2 t155811)
theorem t115770_ok : checkTreeNode 12 85 11 [3,8,1,0,10,4,0,6,0,5,2] [] [] t115770 = true := by
  dsimp only [t115770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155811_ok]
  decide +kernel
def t115769 : CertTree := (.conflictDup 0 2 2 4)
theorem t115769_ok : checkTreeNode 12 85 11 [3,8,1,10,0,4,0,6,0,5,2] [] [] t115769 = true := by
  decide +kernel
def t115768 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t115768_ok : checkTreeNode 12 85 11 [3,8,1,0,0,4,0,6,0,5,2] [10] [] t115768 = true := by
  decide +kernel
def t76598 : CertTree := (.dual 8 [(1,p 0x1120e60e728b14830e1882),(1,p 0x88e730b14830e1882)] [])
theorem t76598_ok : checkTreeNode 12 85 10 [3,0,1,0,8,4,0,6,9,5,2] [] [] t76598 = true := by
  decide +kernel
def t76597 : CertTree := (.dual 10006 [(455,p 0x5cb4a05a4e2d2614929120831a3082),(303,p 0xb94940910830e1882),(1060,p 0x14948910830e1882)] [])
theorem t76597_ok : checkTreeNode 12 85 10 [3,0,1,0,8,4,9,6,0,5,2] [] [] t76597 = true := by
  decide +kernel
def t76596 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76596_ok : checkTreeNode 12 85 10 [3,0,1,9,8,4,0,6,0,5,2] [] [] t76596 = true := by
  decide +kernel
def t76595 : CertTree := (.conflictDup 0 2 4 6)
theorem t76595_ok : checkTreeNode 12 85 10 [3,9,1,0,8,4,0,6,0,5,2] [] [] t76595 = true := by
  decide +kernel
def t76594 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76594_ok : checkTreeNode 12 85 10 [3,0,1,0,8,4,0,6,0,5,2] [9] [] t76594 = true := by
  decide +kernel
def t76593 : CertTree := (.branch false t115768 [(3,t115769),(4,t115770),(6,t115771),(8,t115772)])
theorem t76593_ok : checkTreeNode 12 85 10 [3,8,1,0,0,4,0,6,0,5,2] [] [] t76593 = true := by
  dsimp only [t76593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115768_ok,t115769_ok,t115770_ok,t115771_ok,t115772_ok]
  decide +kernel
def t76592 : CertTree := (.dual 8 [(1,p 0x1120e60e728b14830e1882),(1,p 0x88e730b14830e1882)] [])
theorem t76592_ok : checkTreeNode 12 85 10 [3,0,1,0,6,4,0,8,9,5,2] [] [] t76592 = true := by
  decide +kernel
def t76591 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb94940b14830e1882),(3,p 0x1884)] [])
theorem t76591_ok : checkTreeNode 12 85 10 [3,0,1,0,6,4,9,8,0,5,2] [] [] t76591 = true := by
  decide +kernel
def t76590 : CertTree := (.conflictDup 2 4 4 6)
theorem t76590_ok : checkTreeNode 12 85 10 [3,0,1,9,6,4,0,8,0,5,2] [] [] t76590 = true := by
  decide +kernel
def t76589 : CertTree := (.conflictDup 1 3 4 6)
theorem t76589_ok : checkTreeNode 12 85 10 [3,9,1,0,6,4,0,8,0,5,2] [] [] t76589 = true := by
  decide +kernel
def t76588 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76588_ok : checkTreeNode 12 85 10 [3,0,1,0,6,4,0,8,0,5,2] [9] [] t76588 = true := by
  decide +kernel
def t41394 : CertTree := (.dual 10000 [(769,p 0x2641cc44d1883122082),(385,p 0x2241cc3cd1083122082),(384,p 0x2241cc3c910830e1882),(385,p 0x1e39cc34910830e1882)] [])
theorem t41394_ok : checkTreeNode 12 85 9 [3,0,1,0,0,4,0,6,8,5,2] [] [] t41394 = true := by
  decide +kernel
def t41393 : CertTree := (.dual 10004 [(217,p 0xb96940b49c524c44f1c83162882),(653,p 0xb96940b49c4a4c44d1883122082),(1087,p 0x4a5234910830e1882)] [])
theorem t41393_ok : checkTreeNode 12 85 9 [3,0,1,0,0,4,8,6,0,5,2] [] [] t41393 = true := by
  decide +kernel
def t41392 : CertTree := (.branch false t76594 [(1,t76595),(3,t76596),(6,t76597),(8,t76598)])
theorem t41392_ok : checkTreeNode 12 85 9 [3,0,1,0,8,4,0,6,0,5,2] [] [] t41392 = true := by
  dsimp only [t41392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76594_ok,t76595_ok,t76596_ok,t76597_ok,t76598_ok]
  decide +kernel
def t41391 : CertTree := (.dual 10003 [(70,p 0xb9694172ce622414820a31e3082),(210,p 0xb96941320e61e314818a3122082),(979,p 0xb96941320e61e314814a3122082),(210,p 0xb92941120e61e314814a3122082),(209,p 0x2239cc14a50e1882)] [])
theorem t41391_ok : checkTreeNode 12 85 9 [3,0,1,8,0,4,0,6,0,5,2] [] [] t41391 = true := by
  decide +kernel
def t41390 : CertTree := (.advance 1 3 t76593)
theorem t41390_ok : checkTreeNode 12 85 9 [3,8,1,0,0,4,0,6,0,5,2] [] [] t41390 = true := by
  dsimp only [t41390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76593_ok]
  decide +kernel
def t41389 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t41389_ok : checkTreeNode 12 85 9 [3,0,1,0,0,4,0,6,0,5,2] [8] [] t41389 = true := by
  decide +kernel
def t41388 : CertTree := (.dual 10004 [(667,p 0x5cb41c5a0c44f1c83162082),(1333,p 0x421034910830e1882)] [])
theorem t41388_ok : checkTreeNode 12 85 9 [3,0,1,0,0,4,6,0,8,5,2] [] [] t41388 = true := by
  decide +kernel
def t41387 : CertTree := (.dual 10004 [(217,p 0xb96940b49c524c44f1c83162882),(653,p 0xb96940b49c4a4c44d1883122082),(1087,p 0x4a5234910830e1882)] [])
theorem t41387_ok : checkTreeNode 12 85 9 [3,0,1,0,0,4,6,8,0,5,2] [] [] t41387 = true := by
  decide +kernel
def t41386 : CertTree := (.dual 10004 [(103,p 0xbae5a0e2d0610828f1c831a3082),(412,p 0xbae5a0e2d0610828f1c831a2882),(104,p 0xbae5a0e250610828f1c831a2882),(927,p 0x2e890838910830e1882),(310,p 0x84201884)] [])
theorem t41386_ok : checkTreeNode 12 85 9 [3,0,1,0,8,4,6,0,0,5,2] [] [] t41386 = true := by
  decide +kernel
def t41385 : CertTree := (.dual 10002 [(1111,p 0xbae4a0e21061e314818a3122082),(556,p 0xba6420e21061a294814a3122082)] [])
theorem t41385_ok : checkTreeNode 12 85 9 [3,0,1,8,0,4,6,0,0,5,2] [] [] t41385 = true := by
  decide +kernel
def t41384 : CertTree := (.dual 4 [(1,p 0x1721081a2108),(1,p 0x132108162108),(1,p 0x2108162108),(1,p 0x84202108)] [])
theorem t41384_ok : checkTreeNode 12 85 9 [3,8,1,0,0,4,6,0,0,5,2] [] [] t41384 = true := by
  decide +kernel
def t41383 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t41383_ok : checkTreeNode 12 85 9 [3,0,1,0,0,4,6,0,0,5,2] [8] [] t41383 = true := by
  decide +kernel
def t41382 : CertTree := (.dual 9 [(1,p 0x5d320e60e728d1883121882),(1,p 0x4cf1ce60e728910830e1882)] [])
theorem t41382_ok : checkTreeNode 12 85 9 [3,0,1,0,6,4,0,0,8,5,2] [] [] t41382 = true := by
  decide +kernel
def t41381 : CertTree := (.branch false t76588 [(1,t76589),(3,t76590),(6,t76591),(8,t76592)])
theorem t41381_ok : checkTreeNode 12 85 9 [3,0,1,0,6,4,0,8,0,5,2] [] [] t41381 = true := by
  dsimp only [t41381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76588_ok,t76589_ok,t76590_ok,t76591_ok,t76592_ok]
  decide +kernel
def t41380 : CertTree := (.dual 10004 [(103,p 0xbae5a0e2d0610828f1c831a3082),(412,p 0xbae5a0e2d0610828f1c831a2882),(104,p 0xbae5a0e250610828f1c831a2882),(927,p 0x2e890838910830e1882),(310,p 0x84201884)] [])
theorem t41380_ok : checkTreeNode 12 85 9 [3,0,1,0,6,4,8,0,0,5,2] [] [] t41380 = true := by
  decide +kernel
def t41379 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t41379_ok : checkTreeNode 12 85 9 [3,0,1,8,6,4,0,0,0,5,2] [] [] t41379 = true := by
  decide +kernel
def t41378 : CertTree := (.dual 4 [(1,p 0x1744739c2108),(1,p 0x1344739c2108),(2,p 0x44739c2108)] [])
theorem t41378_ok : checkTreeNode 12 85 9 [3,8,1,0,6,4,0,0,0,5,2] [] [] t41378 = true := by
  decide +kernel
def t41377 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t41377_ok : checkTreeNode 12 85 9 [3,0,1,0,6,4,0,0,0,5,2] [8] [] t41377 = true := by
  decide +kernel
def t20448 : CertTree := (.branch false t41389 [(1,t41390),(3,t41391),(4,t41392),(6,t41393),(8,t41394)])
theorem t20448_ok : checkTreeNode 12 85 8 [3,0,1,0,0,4,0,6,0,5,2] [] [] t20448 = true := by
  dsimp only [t20448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41389_ok,t41390_ok,t41391_ok,t41392_ok,t41393_ok,t41394_ok]
  decide +kernel
def t20447 : CertTree := (.branch false t41383 [(1,t41384),(3,t41385),(4,t41386),(7,t41387),(8,t41388)])
theorem t20447_ok : checkTreeNode 12 85 8 [3,0,1,0,0,4,6,0,0,5,2] [] [] t20447 = true := by
  dsimp only [t20447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41383_ok,t41384_ok,t41385_ok,t41386_ok,t41387_ok,t41388_ok]
  decide +kernel
def t20446 : CertTree := (.branch false t41377 [(1,t41378),(3,t41379),(6,t41380),(7,t41381),(8,t41382)])
theorem t20446_ok : checkTreeNode 12 85 8 [3,0,1,0,6,4,0,0,0,5,2] [] [] t20446 = true := by
  dsimp only [t20446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41377_ok,t41378_ok,t41379_ok,t41380_ok,t41381_ok,t41382_ok]
  decide +kernel
def t20445 : CertTree := (.dual 10004 [(132,p 0x2e59cc54f1c831a3082),(131,p 0x2e59cc44d1883122082),(790,p 0x2641cc3cd1483122082),(789,p 0x1e39cc34910830e1882)] [])
theorem t20445_ok : checkTreeNode 12 85 8 [3,0,1,0,0,4,0,5,7,6,2] [] [] t20445 = true := by
  decide +kernel
def t20444 : CertTree := (.dual 10003 [(435,p 0xb96940b49c4a4c44d1883162882),(435,p 0x5cb4a05a4e44d1883162082),(869,p 0x525234910830e1882)] [])
theorem t20444_ok : checkTreeNode 12 85 8 [3,0,1,0,0,4,7,5,0,6,2] [] [] t20444 = true := by
  decide +kernel
def t20443 : CertTree := (.dual 10000 [(1154,p 0xb96941320e610728d1883122082),(192,p 0xb96941320e610728b14830e1882),(577,p 0x4a521ce70e1882)] [])
theorem t20443_ok : checkTreeNode 12 85 8 [3,0,1,0,7,4,0,5,0,6,2] [] [] t20443 = true := by
  decide +kernel
def t20442 : CertTree := (.conflictDup 2 4 9 11)
theorem t20442_ok : checkTreeNode 12 85 8 [3,0,1,7,0,4,0,5,0,6,2] [] [] t20442 = true := by
  decide +kernel
def t20441 : CertTree := (.conflictDup 1 3 9 11)
theorem t20441_ok : checkTreeNode 12 85 8 [3,7,1,0,0,4,0,5,0,6,2] [] [] t20441 = true := by
  decide +kernel
def t20440 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t20440_ok : checkTreeNode 12 85 8 [3,0,1,0,0,4,0,5,0,6,2] [7] [] t20440 = true := by
  decide +kernel
def t20439 : CertTree := (.dual 10007 [(78,p 0x5d72ce616728f1c831a3082),(232,p 0x5d320e60e728d1883121882),(620,p 0x5d120e60e728d1883121882),(233,p 0x5d120e60e728b14830e1882),(1008,p 0x4cf1ce60e728910830e1882)] [])
theorem t20439_ok : checkTreeNode 12 85 8 [3,0,1,0,5,4,0,0,7,6,2] [] [] t20439 = true := by
  decide +kernel
def t20438 : CertTree := (.dual 10000 [(1154,p 0xb96941320e610728d1883122082),(192,p 0xb96941320e610728b14830e1882),(577,p 0x4a521ce70e1882)] [])
theorem t20438_ok : checkTreeNode 12 85 8 [3,0,1,0,5,4,0,7,0,6,2] [] [] t20438 = true := by
  decide +kernel
def t20437 : CertTree := (.dual 10000 [(588,p 0xbae5a0e2d0610828f1c831a2882),(294,p 0x5d1210710830910830e1882),(294,p 0x2e890838910830e1882),(295,p 0x2a890838910830e1882),(294,p 0xa90840910830e1882)] [])
theorem t20437_ok : checkTreeNode 12 85 8 [3,0,1,0,5,4,7,0,0,6,2] [] [] t20437 = true := by
  decide +kernel
def t20436 : CertTree := (.conflictDup 2 4 9 11)
theorem t20436_ok : checkTreeNode 12 85 8 [3,0,1,7,5,4,0,0,0,6,2] [] [] t20436 = true := by
  decide +kernel
def t20435 : CertTree := (.conflictDup 1 3 9 11)
theorem t20435_ok : checkTreeNode 12 85 8 [3,7,1,0,5,4,0,0,0,6,2] [] [] t20435 = true := by
  decide +kernel
def t20434 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t20434_ok : checkTreeNode 12 85 8 [3,0,1,0,5,4,0,0,0,6,2] [7] [] t20434 = true := by
  decide +kernel
def t9444 : CertTree := (.dual 10003 [(303,p 0xbae59cc4cf1c831a3082),(152,p 0xbaa49cc44d1883122082),(303,p 0xba641cc3cd1883122082),(1060,p 0x99e39cc34910830e1882)] [])
theorem t9444_ok : checkTreeNode 12 85 7 [3,0,1,0,0,4,0,0,6,5,2] [] [] t9444 = true := by
  decide +kernel
def t9443 : CertTree := (.advance 9 11 t20448)
theorem t9443_ok : checkTreeNode 12 85 7 [3,0,1,0,0,4,0,6,0,5,2] [] [] t9443 = true := by
  dsimp only [t9443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20448_ok]
  decide +kernel
def t9442 : CertTree := (.advance 9 11 t20447)
theorem t9442_ok : checkTreeNode 12 85 7 [3,0,1,0,0,4,6,0,0,5,2] [] [] t9442 = true := by
  dsimp only [t9442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20447_ok]
  decide +kernel
def t9441 : CertTree := (.advance 9 11 t20446)
theorem t9441_ok : checkTreeNode 12 85 7 [3,0,1,0,6,4,0,0,0,5,2] [] [] t9441 = true := by
  dsimp only [t9441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20446_ok]
  decide +kernel
def t9440 : CertTree := (.conflictDup 2 4 9 11)
theorem t9440_ok : checkTreeNode 12 85 7 [3,0,1,6,0,4,0,0,0,5,2] [] [] t9440 = true := by
  decide +kernel
def t9439 : CertTree := (.conflictDup 1 3 9 11)
theorem t9439_ok : checkTreeNode 12 85 7 [3,6,1,0,0,4,0,0,0,5,2] [] [] t9439 = true := by
  decide +kernel
def t9438 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t9438_ok : checkTreeNode 12 85 7 [3,0,1,0,0,4,0,0,0,5,2] [6] [] t9438 = true := by
  decide +kernel
def t9437 : CertTree := (.branch false t20440 [(1,t20441),(3,t20442),(4,t20443),(6,t20444),(8,t20445)])
theorem t9437_ok : checkTreeNode 12 85 7 [3,0,1,0,0,4,0,5,0,6,2] [] [] t9437 = true := by
  dsimp only [t9437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20440_ok,t20441_ok,t20442_ok,t20443_ok,t20444_ok,t20445_ok]
  decide +kernel
def t9436 : CertTree := (.dual 10000 [(769,p 0x2e5a922d482649cc44d1883122082),(385,p 0x2e5a922d482649cc3cd1483122082),(384,p 0x2e5a922d482239cc34910830e1882),(385,p 0x16a50d10840e1882)] [])
theorem t9436_ok : checkTreeNode 12 85 7 [3,0,1,0,0,4,0,5,6,0,2] [] [] t9436 = true := by
  decide +kernel
def t9435 : CertTree := (.dual 10000 [(714,p 0x2eb96940b49c4a4c44f1883162882),(953,p 0xbaa4a5034910830e1882),(238,p 0x16a50b10840a1082)] [])
theorem t9435_ok : checkTreeNode 12 85 7 [3,0,1,0,0,4,6,5,0,0,2] [] [] t9435 = true := by
  decide +kernel
def t9434 : CertTree := (.dual 9999 [(222,p 0x2eb96941320e610728d1883162882),(1111,p 0x2eb96941320e610728d1883121882),(667,p 0x2e4a521ce70e1882)] [])
theorem t9434_ok : checkTreeNode 12 85 7 [3,0,1,0,6,4,0,5,0,0,2] [] [] t9434 = true := by
  decide +kernel
def t9433 : CertTree := (.dual 10003 [(1429,p 0x2eb96941320e61e314818a3122082),(714,p 0x16a50f1ce60a1082)] [])
theorem t9433_ok : checkTreeNode 12 85 7 [3,0,1,6,0,4,0,5,0,0,2] [] [] t9433 = true := by
  decide +kernel
def t9432 : CertTree := (.dual 10000 [(370,p 0x2eb96941324e62268c41852082102),(741,p 0x2eb96941320e61e68a41842082102),(741,p 0xba64a504473986922106),(370,p 0xb92948739c314a),(556,p 0x5a94)] [])
theorem t9432_ok : checkTreeNode 12 85 7 [3,6,1,0,0,4,0,5,0,0,2] [] [] t9432 = true := by
  decide +kernel
def t9431 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f1883162882),(1,p 0x5d72d282641cc3cd1483122082),(2,p 0x5d72d282241cc3cd1083122082),(3,p 0x5cb4a488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t9431_ok : checkTreeNode 12 85 7 [3,0,1,0,0,4,0,5,0,0,2] [6] [] t9431 = true := by
  decide +kernel
def t9430 : CertTree := (.branch false t20434 [(1,t20435),(3,t20436),(6,t20437),(7,t20438),(8,t20439)])
theorem t9430_ok : checkTreeNode 12 85 7 [3,0,1,0,5,4,0,0,0,6,2] [] [] t9430 = true := by
  dsimp only [t9430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20434_ok,t20435_ok,t20436_ok,t20437_ok,t20438_ok,t20439_ok]
  decide +kernel
def t9429 : CertTree := (.dual 10000 [(222,p 0x2e5a925d728e612728f1c831a3082),(222,p 0x2e5a925d324e610728d1883162082),(445,p 0x2e5a925d320e60e728d1883121882),(444,p 0x2e5a924cf1ce60e728b14830e1882),(556,p 0x2e5a924cf1ce60e1882)] [])
theorem t9429_ok : checkTreeNode 12 85 7 [3,0,1,0,5,4,0,0,6,0,2] [] [] t9429 = true := by
  decide +kernel
def t9428 : CertTree := (.dual 9999 [(222,p 0x2eb96941320e610728d1883162882),(1111,p 0x2eb96941320e610728d1883121882),(667,p 0x2e4a521ce70e1882)] [])
theorem t9428_ok : checkTreeNode 12 85 7 [3,0,1,0,5,4,0,6,0,0,2] [] [] t9428 = true := by
  decide +kernel
def t9427 : CertTree := (.dual 10000 [(117,p 0x2ebae5a0e250610828f1c83162882),(430,p 0x2ebae5a0e250610828f1883162882),(117,p 0x2ebae5a0e210610828f1883162882),(78,p 0x175d72d0710830b1483122082),(860,p 0xbae890838910830e1882),(195,p 0xba6890838910830e1882),(234,p 0x5294)] [])
theorem t9427_ok : checkTreeNode 12 85 7 [3,0,1,0,5,4,6,0,0,0,2] [] [] t9427 = true := by
  decide +kernel
def t9426 : CertTree := (.dual 48 [(2,p 0x175d75c939841ca1ce4162882),(1,p 0xbaeba641cc1ce5122082),(2,p 0xbaeba241cc1ce5122082),(3,p 0x5d74511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t9426_ok : checkTreeNode 12 85 7 [3,0,1,6,5,4,0,0,0,0,2] [] [] t9426 = true := by
  decide +kernel
def t9425 : CertTree := (.conflictDup 0 2 4 6)
theorem t9425_ok : checkTreeNode 12 85 7 [3,6,1,0,5,4,0,0,0,0,2] [] [] t9425 = true := by
  decide +kernel
def t9424 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f1883162882),(1,p 0x5d75d320e60e728d1483122082),(2,p 0x5d75d120e60e728d1083122082),(3,p 0xbae8a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t9424_ok : checkTreeNode 12 85 7 [3,0,1,0,5,4,0,0,0,0,2] [6] [] t9424 = true := by
  decide +kernel
def t3726 : CertTree := (.branch false t9438 [(1,t9439),(3,t9440),(4,t9441),(6,t9442),(7,t9443),(8,t9444)])
theorem t3726_ok : checkTreeNode 12 85 6 [3,0,1,0,0,4,0,0,0,5,2] [] [] t3726 = true := by
  dsimp only [t3726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9438_ok,t9439_ok,t9440_ok,t9441_ok,t9442_ok,t9443_ok,t9444_ok]
  decide +kernel
def t3725 : CertTree := (.dual 10 [(1,p 0x5cb524ba649cc3cd1883122082),(1,p 0x5cb52499e39cc3c910830e1882)] [])
theorem t3725_ok : checkTreeNode 12 85 6 [3,0,1,0,0,4,0,0,5,0,2] [] [] t3725 = true := by
  decide +kernel
def t3724 : CertTree := (.branch false t9431 [(1,t9432),(3,t9433),(4,t9434),(6,t9435),(8,t9436),(9,t9437)])
theorem t3724_ok : checkTreeNode 12 85 6 [3,0,1,0,0,4,0,5,0,0,2] [] [] t3724 = true := by
  dsimp only [t3724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9431_ok,t9432_ok,t9433_ok,t9434_ok,t9435_ok,t9436_ok,t9437_ok]
  decide +kernel
def t3723 : CertTree := (.dual 10000 [(588,p 0x5d75cb41c5a0c44f1c831a2882),(588,p 0x2eba2420e34910830e1882),(589,p 0x2eaa2420e34910830e1882)] [])
theorem t3723_ok : checkTreeNode 12 85 6 [3,0,1,0,0,4,5,0,0,0,2] [] [] t3723 = true := by
  decide +kernel
def t3722 : CertTree := (.branch false t9424 [(1,t9425),(3,t9426),(6,t9427),(7,t9428),(8,t9429),(9,t9430)])
theorem t3722_ok : checkTreeNode 12 85 6 [3,0,1,0,5,4,0,0,0,0,2] [] [] t3722 = true := by
  dsimp only [t3722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9424_ok,t9425_ok,t9426_ok,t9427_ok,t9428_ok,t9429_ok,t9430_ok]
  decide +kernel
def t3721 : CertTree := (.dual 10002 [(417,p 0x5d75d320e61e314818a3122082),(416,p 0x5d75d320e61e314814a3122082),(417,p 0x5d755320e61e314814a3122082),(417,p 0x5d74d120e61a314814a3122082),(625,p 0xb52839ce)] [])
theorem t3721_ok : checkTreeNode 12 85 6 [3,0,1,5,0,4,0,0,0,0,2] [] [] t3721 = true := by
  decide +kernel
def t3720 : CertTree := (.dual 10002 [(1053,p 0x5d75d320e61e68a41842082102),(131,p 0x175534473986922106),(132,p 0x174d34473986922106),(263,p 0x174d33c73986922106),(789,p 0x174d13c73986922106),(395,p 0x174d13c7398314a),(132,p 0x154c8420314a)] [])
theorem t3720_ok : checkTreeNode 12 85 6 [3,5,1,0,0,4,0,0,0,0,2] [] [] t3720 = true := by
  decide +kernel
def t3719 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f1883162882),(1,p 0xbaeba641cc3cd1483122082),(2,p 0xbaeba241cc3cd1083122082),(3,p 0x2eba288e730d14840e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t3719_ok : checkTreeNode 12 85 6 [3,0,1,0,0,4,0,0,0,0,2] [5] [] t3719 = true := by
  decide +kernel
def t1173 : CertTree := (.branch false t3719 [(1,t3720),(3,t3721),(4,t3722),(6,t3723),(7,t3724),(8,t3725),(9,t3726)])
theorem t1173_ok : checkTreeNode 12 85 5 [3,0,1,0,0,4,0,0,0,0,2] [] [] t1173 = true := by
  dsimp only [t1173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3719_ok,t3720_ok,t3721_ok,t3722_ok,t3723_ok,t3724_ok,t3725_ok,t3726_ok]
  decide +kernel
end Pure12L85
