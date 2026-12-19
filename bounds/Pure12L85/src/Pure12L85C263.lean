import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t171544 : CertTree := (.conflictDup 4 7 8 11)
theorem t171544_ok : checkTreeNode 12 85 13 [1,7,3,0,6,9,4,0,5,12,2] [] [] t171544 = true := by
  decide +kernel
def t171543 : CertTree := (.dual 8 [(1,p 0x5cb52458a41842082102),(1,p 0x172d49122106)] [])
theorem t171543_ok : checkTreeNode 12 85 13 [1,7,3,0,6,9,4,12,5,0,2] [] [] t171543 = true := by
  decide +kernel
def t171542 : CertTree := (.conflictDup 2 4 4 6)
theorem t171542_ok : checkTreeNode 12 85 13 [1,7,3,12,6,9,4,0,5,0,2] [] [] t171542 = true := by
  decide +kernel
def t171541 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t171541_ok : checkTreeNode 12 85 13 [1,7,3,0,6,9,4,0,5,0,2] [12] [] t171541 = true := by
  decide +kernel
def t171540 : CertTree := (.conflictDup 4 6 8 11)
theorem t171540_ok : checkTreeNode 12 85 13 [1,6,3,0,8,11,4,0,5,12,2] [] [] t171540 = true := by
  decide +kernel
def t171539 : CertTree := (.dual 8 [(1,p 0x5cb52458a41842082102),(1,p 0x172d49122106)] [])
theorem t171539_ok : checkTreeNode 12 85 13 [1,6,3,0,8,11,4,12,5,0,2] [] [] t171539 = true := by
  decide +kernel
def t171538 : CertTree := (.conflictDup 2 4 5 7)
theorem t171538_ok : checkTreeNode 12 85 13 [1,6,3,12,8,11,4,0,5,0,2] [] [] t171538 = true := by
  decide +kernel
def t171537 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t171537_ok : checkTreeNode 12 85 13 [1,6,3,0,8,11,4,0,5,0,2] [12] [] t171537 = true := by
  decide +kernel
def t136750 : CertTree := (.branch false t171541 [(3,t171542),(7,t171543),(9,t171544)])
theorem t136750_ok : checkTreeNode 12 85 12 [1,7,3,0,6,9,4,0,5,0,2] [] [] t136750 = true := by
  dsimp only [t136750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171541_ok,t171542_ok,t171543_ok,t171544_ok]
  decide +kernel
def t136749 : CertTree := (.dual 10 [(1,p 0x264a0e3c731458a41842082102),(2,p 0x990838f18c5122106)] [])
theorem t136749_ok : checkTreeNode 12 85 12 [1,6,3,0,8,0,4,0,5,11,2] [] [] t136749 = true := by
  decide +kernel
def t136748 : CertTree := (.dual 8 [(1,p 0x2e5a9244731458a41842082102),(1,p 0xb96a48f18c5122106)] [])
theorem t136748_ok : checkTreeNode 12 85 12 [1,6,3,0,8,0,4,11,5,0,2] [] [] t136748 = true := by
  decide +kernel
def t136747 : CertTree := (.branch false t171537 [(3,t171538),(7,t171539),(9,t171540)])
theorem t136747_ok : checkTreeNode 12 85 12 [1,6,3,0,8,11,4,0,5,0,2] [] [] t136747 = true := by
  dsimp only [t136747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171537_ok,t171538_ok,t171539_ok,t171540_ok]
  decide +kernel
def t136746 : CertTree := (.dual 10001 [(241,p 0x2e5a925c941c88e62873103986),(964,p 0x172d492e4a0e4473143188),(60,p 0x172d492a4a0e4473143188),(181,p 0x172d4926420e4473143188),(120,p 0xb96a49121071e318a),(121,p 0x5a9444841c398c)] [])
theorem t136746_ok : checkTreeNode 12 85 12 [1,6,3,11,8,0,4,0,5,0,2] [] [] t136746 = true := by
  decide +kernel
def t136745 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t136745_ok : checkTreeNode 12 85 12 [1,6,3,0,8,0,4,0,5,0,2] [11] [] t136745 = true := by
  decide +kernel
def t98123 : CertTree := (.advance 0 3 t136750)
theorem t98123_ok : checkTreeNode 12 85 11 [1,7,3,0,6,9,4,0,5,0,2] [] [] t98123 = true := by
  dsimp only [t98123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136750_ok]
  decide +kernel
def t98122 : CertTree := (.branch false t136745 [(3,t136746),(5,t136747),(7,t136748),(9,t136749)])
theorem t98122_ok : checkTreeNode 12 85 11 [1,6,3,0,8,0,4,0,5,0,2] [] [] t98122 = true := by
  dsimp only [t98122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136745_ok,t136746_ok,t136747_ok,t136748_ok,t136749_ok]
  decide +kernel
def t60263 : CertTree := (.conflictDup 6 8 8 11)
theorem t60263_ok : checkTreeNode 12 85 10 [1,0,3,0,7,0,4,9,5,6,2] [] [] t60263 = true := by
  decide +kernel
def t60262 : CertTree := (.conflictDup 5 7 8 11)
theorem t60262_ok : checkTreeNode 12 85 10 [1,0,3,0,7,9,4,0,5,6,2] [] [] t60262 = true := by
  decide +kernel
def t60261 : CertTree := (.dual 20 [(1,p 0x2e5a0e44731439881cc3162882),(1,p 0x2e5a0e447314398818c3162882),(1,p 0x890838f18c50e1882)] [])
theorem t60261_ok : checkTreeNode 12 85 10 [1,0,3,9,7,0,4,0,5,6,2] [] [] t60261 = true := by
  decide +kernel
def t60260 : CertTree := (.conflictDup 0 3 8 11)
theorem t60260_ok : checkTreeNode 12 85 10 [1,9,3,0,7,0,4,0,5,6,2] [] [] t60260 = true := by
  decide +kernel
def t60259 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t60259_ok : checkTreeNode 12 85 10 [1,0,3,0,7,0,4,0,5,6,2] [9] [] t60259 = true := by
  decide +kernel
def t60258 : CertTree := (.conflictDup 6 8 8 11)
theorem t60258_ok : checkTreeNode 12 85 10 [1,0,3,7,0,0,4,9,5,6,2] [] [] t60258 = true := by
  decide +kernel
def t60257 : CertTree := (.conflictDup 5 7 8 11)
theorem t60257_ok : checkTreeNode 12 85 10 [1,0,3,7,0,9,4,0,5,6,2] [] [] t60257 = true := by
  decide +kernel
def t60256 : CertTree := (.dual 20 [(1,p 0x2e5a0e44731439881cc3162882),(1,p 0x2e5a0e447314398818c3162882),(1,p 0x890838f18c50e1882)] [])
theorem t60256_ok : checkTreeNode 12 85 10 [1,0,3,7,9,0,4,0,5,6,2] [] [] t60256 = true := by
  decide +kernel
def t60255 : CertTree := (.conflictDup 0 3 8 11)
theorem t60255_ok : checkTreeNode 12 85 10 [1,9,3,7,0,0,4,0,5,6,2] [] [] t60255 = true := by
  decide +kernel
def t60254 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t60254_ok : checkTreeNode 12 85 10 [1,0,3,7,0,0,4,0,5,6,2] [9] [] t60254 = true := by
  decide +kernel
def t60253 : CertTree := (.conflictDup 0 3 9 11)
theorem t60253_ok : checkTreeNode 12 85 10 [1,7,3,0,6,0,4,0,5,9,2] [] [] t60253 = true := by
  decide +kernel
def t60252 : CertTree := (.dual 10000 [(357,p 0xb96a48b5205a8e4c931468a41852082902),(714,p 0xb96a48b5205a8e4c831468a41852082902),(358,p 0x2e5a923c63142108)] [])
theorem t60252_ok : checkTreeNode 12 85 10 [1,7,3,0,6,0,4,9,5,0,2] [] [] t60252 = true := by
  decide +kernel
def t60251 : CertTree := (.advance 1 3 t98123)
theorem t60251_ok : checkTreeNode 12 85 10 [1,7,3,0,6,9,4,0,5,0,2] [] [] t60251 = true := by
  dsimp only [t60251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98123_ok]
  decide +kernel
def t60250 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t60250_ok : checkTreeNode 12 85 10 [1,7,3,9,6,0,4,0,5,0,2] [] [] t60250 = true := by
  decide +kernel
def t60249 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t60249_ok : checkTreeNode 12 85 10 [1,7,3,0,6,0,4,0,5,0,2] [9] [] t60249 = true := by
  decide +kernel
def t60248 : CertTree := (.advance 0 3 t98122)
theorem t60248_ok : checkTreeNode 12 85 10 [1,6,3,0,8,0,4,0,5,0,2] [] [] t60248 = true := by
  dsimp only [t60248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98122_ok]
  decide +kernel
def t31938 : CertTree := (.branch false t60259 [(1,t60260),(3,t60261),(5,t60262),(7,t60263)])
theorem t31938_ok : checkTreeNode 12 85 9 [1,0,3,0,7,0,4,0,5,6,2] [] [] t31938 = true := by
  dsimp only [t31938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60259_ok,t60260_ok,t60261_ok,t60262_ok,t60263_ok]
  decide +kernel
def t31937 : CertTree := (.branch false t60254 [(1,t60255),(4,t60256),(5,t60257),(7,t60258)])
theorem t31937_ok : checkTreeNode 12 85 9 [1,0,3,7,0,0,4,0,5,6,2] [] [] t31937 = true := by
  dsimp only [t31937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60254_ok,t60255_ok,t60256_ok,t60257_ok,t60258_ok]
  decide +kernel
def t31936 : CertTree := (.conflictDup 6 8 8 10)
theorem t31936_ok : checkTreeNode 12 85 9 [1,0,3,0,0,6,4,8,5,7,2] [] [] t31936 = true := by
  decide +kernel
def t31935 : CertTree := (.conflictDup 4 6 8 11)
theorem t31935_ok : checkTreeNode 12 85 9 [1,0,3,0,8,6,4,0,5,7,2] [] [] t31935 = true := by
  decide +kernel
def t31934 : CertTree := (.dual 10 [(1,p 0x2e5a0e25061e39481ca3122082),(1,p 0x14a50e1882)] [])
theorem t31934_ok : checkTreeNode 12 85 9 [1,0,3,8,0,6,4,0,5,7,2] [] [] t31934 = true := by
  decide +kernel
def t31933 : CertTree := (.conflictDup 0 2 9 11)
theorem t31933_ok : checkTreeNode 12 85 9 [1,8,3,0,0,6,4,0,5,7,2] [] [] t31933 = true := by
  decide +kernel
def t31932 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t31932_ok : checkTreeNode 12 85 9 [1,0,3,0,0,6,4,0,5,7,2] [8] [] t31932 = true := by
  decide +kernel
def t31931 : CertTree := (.conflictDup 6 8 8 10)
theorem t31931_ok : checkTreeNode 12 85 9 [1,0,3,0,6,0,4,8,5,7,2] [] [] t31931 = true := by
  decide +kernel
def t31930 : CertTree := (.conflictDup 4 6 8 11)
theorem t31930_ok : checkTreeNode 12 85 9 [1,0,3,0,6,8,4,0,5,7,2] [] [] t31930 = true := by
  decide +kernel
def t31929 : CertTree := (.conflictDup 3 5 8 11)
theorem t31929_ok : checkTreeNode 12 85 9 [1,0,3,8,6,0,4,0,5,7,2] [] [] t31929 = true := by
  decide +kernel
def t31928 : CertTree := (.conflictDup 0 2 9 11)
theorem t31928_ok : checkTreeNode 12 85 9 [1,8,3,0,6,0,4,0,5,7,2] [] [] t31928 = true := by
  decide +kernel
def t31927 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t31927_ok : checkTreeNode 12 85 9 [1,0,3,0,6,0,4,0,5,7,2] [8] [] t31927 = true := by
  decide +kernel
def t31926 : CertTree := (.branch false t60249 [(3,t60250),(5,t60251),(7,t60252),(9,t60253)])
theorem t31926_ok : checkTreeNode 12 85 9 [1,7,3,0,6,0,4,0,5,0,2] [] [] t31926 = true := by
  dsimp only [t31926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60249_ok,t60250_ok,t60251_ok,t60252_ok,t60253_ok]
  decide +kernel
def t31925 : CertTree := (.conflictDup 0 3 9 11)
theorem t31925_ok : checkTreeNode 12 85 9 [1,6,3,0,0,0,4,0,5,8,2] [] [] t31925 = true := by
  decide +kernel
def t31924 : CertTree := (.dual 9998 [(588,p 0x172d4916a40a51c9a268a41852082902),(588,p 0xb96a48b52099e58a41842082102),(1177,p 0xb5286962108),(588,p 0x1a294a)] [])
theorem t31924_ok : checkTreeNode 12 85 9 [1,6,3,0,0,0,4,8,5,0,2] [] [] t31924 = true := by
  decide +kernel
def t31923 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e58841842082102),(1666,p 0x5a942108162108),(1667,p 0x294a)] [])
theorem t31923_ok : checkTreeNode 12 85 9 [1,6,3,0,0,8,4,0,5,0,2] [] [] t31923 = true := by
  decide +kernel
def t31922 : CertTree := (.advance 1 3 t60248)
theorem t31922_ok : checkTreeNode 12 85 9 [1,6,3,0,8,0,4,0,5,0,2] [] [] t31922 = true := by
  dsimp only [t31922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60248_ok]
  decide +kernel
def t31921 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t31921_ok : checkTreeNode 12 85 9 [1,6,3,8,0,0,4,0,5,0,2] [] [] t31921 = true := by
  decide +kernel
def t31920 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a278c41852082902),(1,p 0x2e5a925c941c89e68a41842082102),(2,p 0x2e5a925c841c89e68841842082102),(3,p 0x2e5a9244841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t31920_ok : checkTreeNode 12 85 9 [1,6,3,0,0,0,4,0,5,0,2] [8] [] t31920 = true := by
  decide +kernel
def t15970 : CertTree := (.conflictDup 6 8 8 10)
theorem t15970_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,4,7,5,6,2] [] [] t15970 = true := by
  decide +kernel
def t15969 : CertTree := (.conflictDup 5 7 8 10)
theorem t15969_ok : checkTreeNode 12 85 8 [1,0,3,0,0,7,4,0,5,6,2] [] [] t15969 = true := by
  decide +kernel
def t15968 : CertTree := (.advance 9 11 t31938)
theorem t15968_ok : checkTreeNode 12 85 8 [1,0,3,0,7,0,4,0,5,6,2] [] [] t15968 = true := by
  dsimp only [t15968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31938_ok]
  decide +kernel
def t15967 : CertTree := (.advance 9 11 t31937)
theorem t15967_ok : checkTreeNode 12 85 8 [1,0,3,7,0,0,4,0,5,6,2] [] [] t15967 = true := by
  dsimp only [t15967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31937_ok]
  decide +kernel
def t15966 : CertTree := (.conflictDup 0 2 9 11)
theorem t15966_ok : checkTreeNode 12 85 8 [1,7,3,0,0,0,4,0,5,6,2] [] [] t15966 = true := by
  decide +kernel
def t15965 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t15965_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,4,0,5,6,2] [7] [] t15965 = true := by
  decide +kernel
def t15964 : CertTree := (.branch false t31932 [(1,t31933),(3,t31934),(4,t31935),(7,t31936)])
theorem t15964_ok : checkTreeNode 12 85 8 [1,0,3,0,0,6,4,0,5,7,2] [] [] t15964 = true := by
  dsimp only [t15964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31932_ok,t31933_ok,t31934_ok,t31935_ok,t31936_ok]
  decide +kernel
def t15963 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t15963_ok : checkTreeNode 12 85 8 [1,0,3,0,0,6,4,7,5,0,2] [] [] t15963 = true := by
  decide +kernel
def t15962 : CertTree := (.dual 10004 [(192,p 0x172d492e5a0e2d0616828f1c831a3082),(193,p 0x172d492e5a0e250612828f1c831a3082),(1538,p 0x5cb524990838b10830e1882)] [])
theorem t15962_ok : checkTreeNode 12 85 8 [1,0,3,0,7,6,4,0,5,0,2] [] [] t15962 = true := by
  decide +kernel
def t15961 : CertTree := (.conflictDup 2 4 5 7)
theorem t15961_ok : checkTreeNode 12 85 8 [1,0,3,7,0,6,4,0,5,0,2] [] [] t15961 = true := by
  decide +kernel
def t15960 : CertTree := (.conflictDup 1 3 5 7)
theorem t15960_ok : checkTreeNode 12 85 8 [1,7,3,0,0,6,4,0,5,0,2] [] [] t15960 = true := by
  decide +kernel
def t15959 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t15959_ok : checkTreeNode 12 85 8 [1,0,3,0,0,6,4,0,5,0,2] [7] [] t15959 = true := by
  decide +kernel
def t15958 : CertTree := (.branch false t31927 [(1,t31928),(3,t31929),(5,t31930),(7,t31931)])
theorem t15958_ok : checkTreeNode 12 85 8 [1,0,3,0,6,0,4,0,5,7,2] [] [] t15958 = true := by
  dsimp only [t15958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31927_ok,t31928_ok,t31929_ok,t31930_ok,t31931_ok]
  decide +kernel
def t15957 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t15957_ok : checkTreeNode 12 85 8 [1,0,3,0,6,0,4,7,5,0,2] [] [] t15957 = true := by
  decide +kernel
def t15956 : CertTree := (.dual 10004 [(192,p 0x172d492e5a0e2d0616828f1c831a3082),(193,p 0x172d492e5a0e250612828f1c831a3082),(1538,p 0x5cb524990838b10830e1882)] [])
theorem t15956_ok : checkTreeNode 12 85 8 [1,0,3,0,6,7,4,0,5,0,2] [] [] t15956 = true := by
  decide +kernel
def t15955 : CertTree := (.dual 10000 [(117,p 0x172d492e5a0e4c831439881cc3162882),(430,p 0x172d492e5a0e4c8314398818c3162882),(117,p 0x172d492e5a0e448314398818c3162882),(78,p 0x5cb524b9683911cc5122082),(860,p 0x5cb524890838f18c50e1882),(195,p 0x2d4a22420e1cc60e1882),(234,p 0x5294)] [])
theorem t15955_ok : checkTreeNode 12 85 8 [1,0,3,7,6,0,4,0,5,0,2] [] [] t15955 = true := by
  decide +kernel
def t15954 : CertTree := (.advance 0 2 t31926)
theorem t15954_ok : checkTreeNode 12 85 8 [1,7,3,0,6,0,4,0,5,0,2] [] [] t15954 = true := by
  dsimp only [t15954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31926_ok]
  decide +kernel
def t15953 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f1883162882),(1,p 0x2e5a925c941c88e628d1483122082),(2,p 0x2e5a925c841c88e628d1083122082),(3,p 0xb96a49121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t15953_ok : checkTreeNode 12 85 8 [1,0,3,0,6,0,4,0,5,0,2] [7] [] t15953 = true := by
  decide +kernel
def t15952 : CertTree := (.branch false t31920 [(3,t31921),(4,t31922),(5,t31923),(7,t31924),(9,t31925)])
theorem t15952_ok : checkTreeNode 12 85 8 [1,6,3,0,0,0,4,0,5,0,2] [] [] t15952 = true := by
  dsimp only [t15952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31920_ok,t31921_ok,t31922_ok,t31923_ok,t31924_ok,t31925_ok]
  decide +kernel
def t7368 : CertTree := (.branch false t15965 [(1,t15966),(3,t15967),(4,t15968),(5,t15969),(7,t15970)])
theorem t7368_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,4,0,5,6,2] [] [] t7368 = true := by
  dsimp only [t7368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15965_ok,t15966_ok,t15967_ok,t15968_ok,t15969_ok,t15970_ok]
  decide +kernel
def t7367 : CertTree := (.dual 9998 [(526,p 0x2e5a922d4816a39344f1883162882),(181,p 0x2e5a922d4816a39344b1483162882),(115,p 0x2e5a922d4816a39344b1483122082),(181,p 0x2e5a922d4816a39144b1483122082),(148,p 0x16a5112c910830e1882),(148,p 0x5a9444b10840e1882),(543,p 0x5a9434b10840a1082),(148,p 0x16a50d14a50a1082)] [])
theorem t7367_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,4,6,5,0,2] [] [] t7367 = true := by
  decide +kernel
def t7366 : CertTree := (.branch false t15959 [(1,t15960),(3,t15961),(4,t15962),(7,t15963),(9,t15964)])
theorem t7366_ok : checkTreeNode 12 85 7 [1,0,3,0,0,6,4,0,5,0,2] [] [] t7366 = true := by
  dsimp only [t7366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15959_ok,t15960_ok,t15961_ok,t15962_ok,t15963_ok,t15964_ok]
  decide +kernel
def t7365 : CertTree := (.branch false t15953 [(1,t15954),(3,t15955),(5,t15956),(7,t15957),(9,t15958)])
theorem t7365_ok : checkTreeNode 12 85 7 [1,0,3,0,6,0,4,0,5,0,2] [] [] t7365 = true := by
  dsimp only [t7365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15953_ok,t15954_ok,t15955_ok,t15956_ok,t15957_ok,t15958_ok]
  decide +kernel
def t7364 : CertTree := (.dual 10000 [(655,p 0x2e5a925cb41c99e39481ca3162882),(178,p 0x2e5a925cb41c99e394818a3122082),(298,p 0x172d49264a0e3cd14a4122082),(476,p 0x172d4910840f14a50e1882)] [])
theorem t7364_ok : checkTreeNode 12 85 7 [1,0,3,6,0,0,4,0,5,0,2] [] [] t7364 = true := by
  decide +kernel
def t7363 : CertTree := (.advance 0 2 t15952)
theorem t7363_ok : checkTreeNode 12 85 7 [1,6,3,0,0,0,4,0,5,0,2] [] [] t7363 = true := by
  dsimp only [t7363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15952_ok]
  decide +kernel
def t7362 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f1883162882),(1,p 0x5cb524b9283913cd1483122082),(2,p 0x5cb524b9083913cd1083122082),(3,p 0x172d4922420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t7362_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,4,0,5,0,2] [6] [] t7362 = true := by
  decide +kernel
def t2870 : CertTree := (.branch false t7362 [(1,t7363),(3,t7364),(4,t7365),(5,t7366),(7,t7367),(9,t7368)])
theorem t2870_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,4,0,5,0,2] [] [] t2870 = true := by
  dsimp only [t2870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7362_ok,t7363_ok,t7364_ok,t7365_ok,t7366_ok,t7367_ok,t7368_ok]
  decide +kernel
end Pure12L85
