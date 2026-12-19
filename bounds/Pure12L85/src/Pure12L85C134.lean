import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210922 : CertTree := (.conflictDup 3 6 7 9)
theorem t210922_ok : checkTreeNode 12 85 17 [2,5,0,6,13,1,9,16,4,8,3] [] [] t210922 = true := by
  decide +kernel
def t210921 : CertTree := (.conflictDup 0 3 4 7)
theorem t210921_ok : checkTreeNode 12 85 17 [2,5,16,6,13,1,9,0,4,8,3] [] [] t210921 = true := by
  decide +kernel
def t210920 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t210920_ok : checkTreeNode 12 85 17 [2,5,0,6,13,1,9,0,4,8,3] [16] [] t210920 = true := by
  decide +kernel
def t210193 : CertTree := (.branch false t210920 [(2,t210921),(7,t210922)])
theorem t210193_ok : checkTreeNode 12 85 16 [2,5,0,6,13,1,9,0,4,8,3] [] [] t210193 = true := by
  dsimp only [t210193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210920_ok,t210921_ok,t210922_ok]
  decide +kernel
def t208114 : CertTree := (.advance 8 11 t210193)
theorem t208114_ok : checkTreeNode 12 85 15 [2,5,0,6,13,1,9,0,4,8,3] [] [] t208114 = true := by
  dsimp only [t208114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210193_ok]
  decide +kernel
def t208113 : CertTree := (.conflictDup 0 4 7 10)
theorem t208113_ok : checkTreeNode 12 85 15 [2,5,13,6,0,1,9,14,4,8,3] [] [] t208113 = true := by
  decide +kernel
def t208112 : CertTree := (.conflictDup 4 6 8 11)
theorem t208112_ok : checkTreeNode 12 85 15 [2,5,13,6,14,1,9,0,4,8,3] [] [] t208112 = true := by
  decide +kernel
def t208111 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t208111_ok : checkTreeNode 12 85 15 [2,5,13,6,0,1,9,0,4,8,3] [14] [] t208111 = true := by
  decide +kernel
def t201568 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t201568_ok : checkTreeNode 12 85 14 [2,5,0,6,0,1,9,13,4,8,3] [] [] t201568 = true := by
  decide +kernel
def t201567 : CertTree := (.advance 4 6 t208114)
theorem t201567_ok : checkTreeNode 12 85 14 [2,5,0,6,13,1,9,0,4,8,3] [] [] t201567 = true := by
  dsimp only [t201567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208114_ok]
  decide +kernel
def t201566 : CertTree := (.branch false t208111 [(4,t208112),(7,t208113)])
theorem t201566_ok : checkTreeNode 12 85 14 [2,5,13,6,0,1,9,0,4,8,3] [] [] t201566 = true := by
  dsimp only [t201566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208111_ok,t208112_ok,t208113_ok]
  decide +kernel
def t201565 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t201565_ok : checkTreeNode 12 85 14 [2,5,0,6,0,1,9,0,4,8,3] [13] [] t201565 = true := by
  decide +kernel
def t186415 : CertTree := (.branch false t201565 [(2,t201566),(4,t201567),(7,t201568)])
theorem t186415_ok : checkTreeNode 12 85 13 [2,5,0,6,0,1,9,0,4,8,3] [] [] t186415 = true := by
  dsimp only [t186415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201565_ok,t201566_ok,t201567_ok,t201568_ok]
  decide +kernel
def t157558 : CertTree := (.advance 8 10 t186415)
theorem t157558_ok : checkTreeNode 12 85 12 [2,5,0,6,0,1,9,0,4,8,3] [] [] t157558 = true := by
  dsimp only [t157558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186415_ok]
  decide +kernel
def t117636 : CertTree := (.advance 9 11 t157558)
theorem t117636_ok : checkTreeNode 12 85 11 [2,5,0,6,0,1,9,0,4,8,3] [] [] t117636 = true := by
  dsimp only [t117636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157558_ok]
  decide +kernel
def t78744 : CertTree := (.dual 5 [(1,p 0x1320e61a314824418818c2),(1,p 0x294a)] [])
theorem t78744_ok : checkTreeNode 12 85 10 [2,6,0,5,0,1,0,9,4,7,3] [] [] t78744 = true := by
  decide +kernel
def t78743 : CertTree := (.conflictDup 5 7 9 11)
theorem t78743_ok : checkTreeNode 12 85 10 [2,6,0,5,0,1,9,0,4,7,3] [] [] t78743 = true := by
  decide +kernel
def t78742 : CertTree := (.conflictDup 4 6 9 11)
theorem t78742_ok : checkTreeNode 12 85 10 [2,6,0,5,9,1,0,0,4,7,3] [] [] t78742 = true := by
  decide +kernel
def t78741 : CertTree := (.conflictDup 2 4 8 11)
theorem t78741_ok : checkTreeNode 12 85 10 [2,6,9,5,0,1,0,0,4,7,3] [] [] t78741 = true := by
  decide +kernel
def t78740 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78740_ok : checkTreeNode 12 85 10 [2,6,0,5,0,1,0,0,4,7,3] [9] [] t78740 = true := by
  decide +kernel
def t78739 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t78739_ok : checkTreeNode 12 85 10 [2,5,0,6,0,1,0,9,4,8,3] [] [] t78739 = true := by
  decide +kernel
def t78738 : CertTree := (.advance 5 7 t117636)
theorem t78738_ok : checkTreeNode 12 85 10 [2,5,0,6,0,1,9,0,4,8,3] [] [] t78738 = true := by
  dsimp only [t78738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117636_ok]
  decide +kernel
def t78737 : CertTree := (.conflictDup 3 5 8 11)
theorem t78737_ok : checkTreeNode 12 85 10 [2,5,0,6,9,1,0,0,4,8,3] [] [] t78737 = true := by
  decide +kernel
def t78736 : CertTree := (.conflictDup 2 4 8 11)
theorem t78736_ok : checkTreeNode 12 85 10 [2,5,9,6,0,1,0,0,4,8,3] [] [] t78736 = true := by
  decide +kernel
def t78735 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78735_ok : checkTreeNode 12 85 10 [2,5,0,6,0,1,0,0,4,8,3] [9] [] t78735 = true := by
  decide +kernel
def t42872 : CertTree := (.branch false t78740 [(2,t78741),(4,t78742),(6,t78743),(7,t78744)])
theorem t42872_ok : checkTreeNode 12 85 9 [2,6,0,5,0,1,0,0,4,7,3] [] [] t42872 = true := by
  dsimp only [t42872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78740_ok,t78741_ok,t78742_ok,t78743_ok,t78744_ok]
  decide +kernel
def t42871 : CertTree := (.branch false t78735 [(2,t78736),(4,t78737),(6,t78738),(7,t78739)])
theorem t42871_ok : checkTreeNode 12 85 9 [2,5,0,6,0,1,0,0,4,8,3] [] [] t42871 = true := by
  dsimp only [t42871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78735_ok,t78736_ok,t78737_ok,t78738_ok,t78739_ok]
  decide +kernel
def t42870 : CertTree := (.dual 10002 [(294,p 0x172d4916a4172ce626414834618830c2),(882,p 0x172d4916a41120e61e314824418820c2),(295,p 0x172d4916a41120e61a314824318818c2)] [])
theorem t42870_ok : checkTreeNode 12 85 9 [2,5,0,6,0,1,0,8,4,0,3] [] [] t42870 = true := by
  decide +kernel
def t42869 : CertTree := (.dual 10002 [(1111,p 0x172d492a4a0e25061e394824418820c2),(556,p 0x172d4926420e21061e394824418820c2),(2222,p 0x5294)] [])
theorem t42869_ok : checkTreeNode 12 85 9 [2,5,0,6,0,1,8,0,4,0,3] [] [] t42869 = true := by
  decide +kernel
def t42868 : CertTree := (.dual 10000 [(128,p 0x172d492eb96730939449c834618830c2),(598,p 0x172d492e992730839439c834618830c2),(1283,p 0xb96a4933c739818c6)] [])
theorem t42868_ok : checkTreeNode 12 85 9 [2,5,0,6,8,1,0,0,4,0,3] [] [] t42868 = true := by
  decide +kernel
def t42867 : CertTree := (.dual 10000 [(833,p 0x5cb524ba641cc3c62902946),(834,p 0x2e5a924d120e61e3148),(416,p 0xb96a4933c7398314a)] [])
theorem t42867_ok : checkTreeNode 12 85 9 [2,5,8,6,0,1,0,0,4,0,3] [] [] t42867 = true := by
  decide +kernel
def t42866 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t42866_ok : checkTreeNode 12 85 9 [2,5,0,6,0,1,0,0,4,0,3] [8] [] t42866 = true := by
  decide +kernel
def t21561 : CertTree := (.dual 10000 [(345,p 0x2649cc3c62905922082),(345,p 0x2641cc3c62904922082),(689,p 0x2241cc3c62904922082),(345,p 0x2241cc34629048e1082),(345,p 0x1e39cc34629038a1082)] [])
theorem t21561_ok : checkTreeNode 12 85 8 [2,0,0,6,0,1,0,7,4,5,3] [] [] t21561 = true := by
  decide +kernel
def t21560 : CertTree := (.conflictDup 5 7 9 11)
theorem t21560_ok : checkTreeNode 12 85 8 [2,0,0,6,0,1,7,0,4,5,3] [] [] t21560 = true := by
  decide +kernel
def t21559 : CertTree := (.conflictDup 4 6 9 11)
theorem t21559_ok : checkTreeNode 12 85 8 [2,0,0,6,7,1,0,0,4,5,3] [] [] t21559 = true := by
  decide +kernel
def t21558 : CertTree := (.dual 10002 [(625,p 0x5d324e61e394818a3122082),(625,p 0x5d320e61e314814a3122082),(313,p 0x2678e730d18a4122082),(312,p 0xf1ce60a1082)] [])
theorem t21558_ok : checkTreeNode 12 85 8 [2,0,7,6,0,1,0,0,4,5,3] [] [] t21558 = true := by
  decide +kernel
def t21557 : CertTree := (.conflictDup 0 2 8 10)
theorem t21557_ok : checkTreeNode 12 85 8 [2,7,0,6,0,1,0,0,4,5,3] [] [] t21557 = true := by
  decide +kernel
def t21556 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t21556_ok : checkTreeNode 12 85 8 [2,0,0,6,0,1,0,0,4,5,3] [7] [] t21556 = true := by
  decide +kernel
def t21555 : CertTree := (.dual 10000 [(345,p 0x2649cc3c62905922082),(345,p 0x2641cc3c62904922082),(689,p 0x2241cc3c62904922082),(345,p 0x2241cc34629048e1082),(345,p 0x1e39cc34629038a1082)] [])
theorem t21555_ok : checkTreeNode 12 85 8 [2,0,0,5,0,1,0,7,4,6,3] [] [] t21555 = true := by
  decide +kernel
def t21554 : CertTree := (.dual 10 [(1,p 0x5ca41c4a0c3c72906922082),(1,p 0x42102c529048a1082),(1,p 0xa1082)] [])
theorem t21554_ok : checkTreeNode 12 85 8 [2,0,0,5,0,1,7,0,4,6,3] [] [] t21554 = true := by
  decide +kernel
def t21553 : CertTree := (.conflictDup 3 6 8 11)
theorem t21553_ok : checkTreeNode 12 85 8 [2,0,0,5,7,1,0,0,4,6,3] [] [] t21553 = true := by
  decide +kernel
def t21552 : CertTree := (.dual 10002 [(625,p 0x5d324e61e394818a3122082),(625,p 0x5d320e61e314814a3122082),(313,p 0x2678e730d18a4122082),(312,p 0xf1ce60a1082)] [])
theorem t21552_ok : checkTreeNode 12 85 8 [2,0,7,5,0,1,0,0,4,6,3] [] [] t21552 = true := by
  decide +kernel
def t21551 : CertTree := (.conflictDup 0 2 9 11)
theorem t21551_ok : checkTreeNode 12 85 8 [2,7,0,5,0,1,0,0,4,6,3] [] [] t21551 = true := by
  decide +kernel
def t21550 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t21550_ok : checkTreeNode 12 85 8 [2,0,0,5,0,1,0,0,4,6,3] [7] [] t21550 = true := by
  decide +kernel
def t21549 : CertTree := (.advance 0 2 t42872)
theorem t21549_ok : checkTreeNode 12 85 8 [2,6,0,5,0,1,0,0,4,7,3] [] [] t21549 = true := by
  dsimp only [t21549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42872_ok]
  decide +kernel
def t21548 : CertTree := (.dual 40 [(1,p 0x172d4916a4172ce626494834618830c2),(4,p 0x172d4916a41320e61e31482c418820c2)] [])
theorem t21548_ok : checkTreeNode 12 85 8 [2,6,0,5,0,1,0,7,4,0,3] [] [] t21548 = true := by
  decide +kernel
def t21547 : CertTree := (.conflictDup 0 2 5 7)
theorem t21547_ok : checkTreeNode 12 85 8 [2,6,0,5,0,1,7,0,4,0,3] [] [] t21547 = true := by
  decide +kernel
def t21546 : CertTree := (.conflictDup 0 2 4 6)
theorem t21546_ok : checkTreeNode 12 85 8 [2,6,0,5,7,1,0,0,4,0,3] [] [] t21546 = true := by
  decide +kernel
def t21545 : CertTree := (.dual 10001 [(909,p 0x5cb524ba641cc3c62902946),(455,p 0x2e5a924d120e61a3148),(454,p 0x2e5a924511ce61a2948),(455,p 0x5a944511ce61a2948)] [])
theorem t21545_ok : checkTreeNode 12 85 8 [2,6,7,5,0,1,0,0,4,0,3] [] [] t21545 = true := by
  decide +kernel
def t21544 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t21544_ok : checkTreeNode 12 85 8 [2,6,0,5,0,1,0,0,4,0,3] [7] [] t21544 = true := by
  decide +kernel
def t21543 : CertTree := (.branch false t42866 [(2,t42867),(4,t42868),(6,t42869),(7,t42870),(9,t42871)])
theorem t21543_ok : checkTreeNode 12 85 8 [2,5,0,6,0,1,0,0,4,0,3] [] [] t21543 = true := by
  dsimp only [t21543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42866_ok,t42867_ok,t42868_ok,t42869_ok,t42870_ok,t42871_ok]
  decide +kernel
def t10405 : CertTree := (.dual 9998 [(172,p 0x5cb398ba669a3082),(173,p 0x4c839879a5922082),(862,p 0x44839879a4922082),(517,p 0x44739869638e1882)] [])
theorem t10405_ok : checkTreeNode 12 85 7 [2,0,0,0,0,1,0,6,4,5,3] [] [] t10405 = true := by
  decide +kernel
def t10404 : CertTree := (.dual 10001 [(551,p 0xb96838b41899e79a3082),(79,p 0xb96838b41889e7922082),(315,p 0x990838841879248e1882),(866,p 0x1238a1082),(709,p 0x1084)] [])
theorem t10404_ok : checkTreeNode 12 85 7 [2,0,0,0,0,1,6,0,4,5,3] [] [] t10404 = true := by
  decide +kernel
def t10403 : CertTree := (.dual 10001 [(196,p 0xbae59cc2ce51e79a3082),(441,p 0xba639cc1ce51a58e1882),(638,p 0xa9e39cc1ce51a58e1882),(441,p 0xa9e39cc1ce51638e1882),(245,p 0x99e39cc1ce51638e1882),(490,p 0x2239ce10840a1082)] [])
theorem t10403_ok : checkTreeNode 12 85 7 [2,0,0,0,6,1,0,0,4,5,3] [] [] t10403 = true := by
  decide +kernel
def t10402 : CertTree := (.branch false t21556 [(1,t21557),(2,t21558),(4,t21559),(6,t21560),(7,t21561)])
theorem t10402_ok : checkTreeNode 12 85 7 [2,0,0,6,0,1,0,0,4,5,3] [] [] t10402 = true := by
  dsimp only [t10402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21556_ok,t21557_ok,t21558_ok,t21559_ok,t21560_ok,t21561_ok]
  decide +kernel
def t10401 : CertTree := (.dual 10003 [(303,p 0xbae59cc4cf1c831a3082),(152,p 0xbaa49cc44d1883122082),(303,p 0xba641cc3cd1883122082),(1060,p 0x99e39cc34910830e1882)] [])
theorem t10401_ok : checkTreeNode 12 85 7 [2,0,6,0,0,1,0,0,4,5,3] [] [] t10401 = true := by
  decide +kernel
def t10400 : CertTree := (.conflictDup 0 2 9 11)
theorem t10400_ok : checkTreeNode 12 85 7 [2,6,0,0,0,1,0,0,4,5,3] [] [] t10400 = true := by
  decide +kernel
def t10399 : CertTree := (.dual 48 [(2,p 0x175c939889e6962882),(1,p 0x174c839879a5922082),(2,p 0x1744839879a4922082),(3,p 0x1144739869638e1882),(1,p 0x88e738b10840a1082)] [])
theorem t10399_ok : checkTreeNode 12 85 7 [2,0,0,0,0,1,0,0,4,5,3] [6] [] t10399 = true := by
  decide +kernel
def t10398 : CertTree := (.branch false t21550 [(1,t21551),(2,t21552),(4,t21553),(6,t21554),(7,t21555)])
theorem t10398_ok : checkTreeNode 12 85 7 [2,0,0,5,0,1,0,0,4,6,3] [] [] t10398 = true := by
  dsimp only [t10398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21550_ok,t21551_ok,t21552_ok,t21553_ok,t21554_ok,t21555_ok]
  decide +kernel
def t10397 : CertTree := (.dual 9999 [(164,p 0x2e5a922d482e59cc5ca29069a3082),(82,p 0x2e5a922d482649cc4472906922082),(1229,p 0x2e5a922d482241cc3c62904922082)] [])
theorem t10397_ok : checkTreeNode 12 85 7 [2,0,0,5,0,1,0,6,4,0,3] [] [] t10397 = true := by
  decide +kernel
def t10396 : CertTree := (.dual 10003 [(1143,p 0x2e5a925c941c4a0c3c72905922082),(286,p 0x172d4926420e3c72905922082),(1428,p 0xa5281084)] [])
theorem t10396_ok : checkTreeNode 12 85 7 [2,0,0,5,0,1,6,0,4,0,3] [] [] t10396 = true := by
  decide +kernel
def t10395 : CertTree := (.dual 9998 [(294,p 0x2e5a925d728e614728839079a3082),(294,p 0x2e5a925d524e612728739069a3082),(294,p 0x172d492688e730739438e1882),(294,p 0x172d492678e730739438e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t10395_ok : checkTreeNode 12 85 7 [2,0,0,5,6,1,0,0,4,0,3] [] [] t10395 = true := by
  decide +kernel
def t10394 : CertTree := (.dual 10004 [(313,p 0x2e5a925d320e61e394818a3122082),(937,p 0x2e5a925d320e61e314814a3122082),(313,p 0x2e5a924d120e61e314814a3122082),(312,p 0xb94a48f1ce60a1082)] [])
theorem t10394_ok : checkTreeNode 12 85 7 [2,0,6,5,0,1,0,0,4,0,3] [] [] t10394 = true := by
  decide +kernel
def t10393 : CertTree := (.branch false t21544 [(2,t21545),(4,t21546),(6,t21547),(7,t21548),(9,t21549)])
theorem t10393_ok : checkTreeNode 12 85 7 [2,6,0,5,0,1,0,0,4,0,3] [] [] t10393 = true := by
  dsimp only [t10393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21544_ok,t21545_ok,t21546_ok,t21547_ok,t21548_ok,t21549_ok]
  decide +kernel
def t10392 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc4472906962882),(1,p 0x5cb524ba641cc3c62905922082),(2,p 0x5cb524ba241cc3c62904922082),(3,p 0x5cb5248a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t10392_ok : checkTreeNode 12 85 7 [2,0,0,5,0,1,0,0,4,0,3] [6] [] t10392 = true := by
  decide +kernel
def t10391 : CertTree := (.dual 2 [(1,p 0x4cf1ce61a48e18c4),(1,p 0x2108)] [])
theorem t10391_ok : checkTreeNode 12 85 7 [2,5,0,0,0,1,0,0,4,6,3] [] [] t10391 = true := by
  decide +kernel
def t10390 : CertTree := (.dual 10003 [(556,p 0x2e5a922d482649cc44d34418820c2),(555,p 0x2e5a922d482241cc3cd24418820c2),(556,p 0x2e5a922d482241cc3cd24318818c2)] [])
theorem t10390_ok : checkTreeNode 12 85 7 [2,5,0,0,0,1,0,6,4,0,3] [] [] t10390 = true := by
  decide +kernel
def t10389 : CertTree := (.conflictDup 0 2 5 7)
theorem t10389_ok : checkTreeNode 12 85 7 [2,5,0,0,0,1,6,0,4,0,3] [] [] t10389 = true := by
  decide +kernel
def t10388 : CertTree := (.conflictDup 0 2 4 6)
theorem t10388_ok : checkTreeNode 12 85 7 [2,5,0,0,6,1,0,0,4,0,3] [] [] t10388 = true := by
  decide +kernel
def t10387 : CertTree := (.advance 0 2 t21543)
theorem t10387_ok : checkTreeNode 12 85 7 [2,5,0,6,0,1,0,0,4,0,3] [] [] t10387 = true := by
  dsimp only [t10387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21543_ok]
  decide +kernel
def t10386 : CertTree := (.dual 10000 [(357,p 0x2e5a925d72ce62678e41862083102),(357,p 0x2e5a925d324e61e68c41842082102),(1072,p 0xb96a4933c73986922106)] [])
theorem t10386_ok : checkTreeNode 12 85 7 [2,5,6,0,0,1,0,0,4,0,3] [] [] t10386 = true := by
  decide +kernel
def t10385 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t10385_ok : checkTreeNode 12 85 7 [2,5,0,0,0,1,0,0,4,0,3] [6] [] t10385 = true := by
  decide +kernel
def t4234 : CertTree := (.branch false t10399 [(1,t10400),(2,t10401),(3,t10402),(4,t10403),(6,t10404),(7,t10405)])
theorem t4234_ok : checkTreeNode 12 85 6 [2,0,0,0,0,1,0,0,4,5,3] [] [] t4234 = true := by
  dsimp only [t4234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10399_ok,t10400_ok,t10401_ok,t10402_ok,t10403_ok,t10404_ok,t10405_ok]
  decide +kernel
def t4233 : CertTree := (.dual 10002 [(333,p 0x5cb5245a904c939889a6922082),(667,p 0x5cb5245a904c839879a5922082),(667,p 0x5cb5245a904c839869a48e1882),(666,p 0x14a50a1082)] [])
theorem t4233_ok : checkTreeNode 12 85 6 [2,0,0,0,0,1,0,5,4,0,3] [] [] t4233 = true := by
  decide +kernel
def t4232 : CertTree := (.dual 10004 [(63,p 0x5cb524b96838b41899e79a3082),(62,p 0x5cb524b96838b41889e7922082),(1000,p 0x5cb524a92838941879e4922082),(250,p 0x5cb524990838841879248e1882),(313,p 0xb96a48842079248e1882),(375,p 0x5cb52469238a1082)] [])
theorem t4232_ok : checkTreeNode 12 85 6 [2,0,0,0,0,1,5,0,4,0,3] [] [] t4232 = true := by
  decide +kernel
def t4231 : CertTree := (.dual 10005 [(347,p 0x5cb524bae59cc24e51e69a3082),(209,p 0x5cb524ba649cc24e51e69a3082),(833,p 0x5cb524a9e39cc1ce51a38e1882),(278,p 0x2e5a924cf1ce61238e1882)] [])
theorem t4231_ok : checkTreeNode 12 85 6 [2,0,0,0,5,1,0,0,4,0,3] [] [] t4231 = true := by
  decide +kernel
def t4230 : CertTree := (.branch false t10392 [(1,t10393),(2,t10394),(4,t10395),(6,t10396),(7,t10397),(9,t10398)])
theorem t4230_ok : checkTreeNode 12 85 6 [2,0,0,5,0,1,0,0,4,0,3] [] [] t4230 = true := by
  dsimp only [t4230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10392_ok,t10393_ok,t10394_ok,t10395_ok,t10396_ok,t10397_ok,t10398_ok]
  decide +kernel
def t4229 : CertTree := (.dual 10006 [(26,p 0x5cb524bae59cc5cf1c831e3082),(25,p 0x5cb524bae59cc4cf1c831e3082),(26,p 0x5cb524bae59cc4cf1c831a3082),(969,p 0x5cb524ba649cc3cd1883122082),(281,p 0x5cb52499e39cc3c910830e1882),(280,p 0x5cb52489e39cc34910830e1882),(281,p 0x5cb52489e39cc18a50e1882)] [])
theorem t4229_ok : checkTreeNode 12 85 6 [2,0,5,0,0,1,0,0,4,0,3] [] [] t4229 = true := by
  decide +kernel
def t4228 : CertTree := (.branch false t10385 [(2,t10386),(3,t10387),(4,t10388),(6,t10389),(7,t10390),(9,t10391)])
theorem t4228_ok : checkTreeNode 12 85 6 [2,5,0,0,0,1,0,0,4,0,3] [] [] t4228 = true := by
  dsimp only [t4228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10385_ok,t10386_ok,t10387_ok,t10388_ok,t10389_ok,t10390_ok,t10391_ok]
  decide +kernel
def t4227 : CertTree := (.dual 48 [(2,p 0xb96a4975c939889e6962882),(1,p 0xb96a4974c839879a5922082),(2,p 0xb96a49744839879a4922082),(3,p 0xb96a49144739869638e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t4227_ok : checkTreeNode 12 85 6 [2,0,0,0,0,1,0,0,4,0,3] [5] [] t4227 = true := by
  decide +kernel
def t1493 : CertTree := (.dual 48 [(2,p 0x175d75c939889e68a310b),(1,p 0x175d74c839879a5883109),(2,p 0x175d744839879a4883109),(3,p 0x175d14473986963863107),(1,p 0x5a9444739c5884205),(15,p 0x3)] [])
theorem t1493_ok : checkTreeNode 12 85 5 [0,2,0,0,0,1,0,0,0,0,3] [4] [] t1493 = true := by
  decide +kernel
def t1482 : CertTree := (.branch false t4227 [(1,t4228),(2,t4229),(3,t4230),(4,t4231),(6,t4232),(7,t4233),(9,t4234)])
theorem t1482_ok : checkTreeNode 12 85 5 [2,0,0,0,0,1,0,0,4,0,3] [] [] t1482 = true := by
  dsimp only [t1482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4227_ok,t4228_ok,t4229_ok,t4230_ok,t4231_ok,t4232_ok,t4233_ok,t4234_ok]
  decide +kernel
end Pure12L85
