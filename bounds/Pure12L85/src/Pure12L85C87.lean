import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210388 : CertTree := (.conflictDup 5 8 8 11)
theorem t210388_ok : checkTreeNode 12 85 17 [1,9,4,0,6,12,3,8,16,2,5] [] [] t210388 = true := by
  decide +kernel
def t210387 : CertTree := (.conflictDup 1 4 4 8)
theorem t210387_ok : checkTreeNode 12 85 17 [1,9,4,16,6,12,3,8,0,2,5] [] [] t210387 = true := by
  decide +kernel
def t210386 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210386_ok : checkTreeNode 12 85 17 [1,9,4,0,6,12,3,8,0,2,5] [16] [] t210386 = true := by
  decide +kernel
def t208808 : CertTree := (.branch false t210386 [(3,t210387),(8,t210388)])
theorem t208808_ok : checkTreeNode 12 85 16 [1,9,4,0,6,12,3,8,0,2,5] [] [] t208808 = true := by
  dsimp only [t208808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210386_ok,t210387_ok,t210388_ok]
  decide +kernel
def t203436 : CertTree := (.advance 5 7 t208808)
theorem t203436_ok : checkTreeNode 12 85 15 [1,9,4,0,6,12,3,8,0,2,5] [] [] t203436 = true := by
  dsimp only [t203436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208808_ok]
  decide +kernel
def t190801 : CertTree := (.advance 0 3 t203436)
theorem t190801_ok : checkTreeNode 12 85 14 [1,9,4,0,6,12,3,8,0,2,5] [] [] t190801 = true := by
  dsimp only [t190801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203436_ok]
  decide +kernel
def t165747 : CertTree := (.conflictDup 0 3 8 10)
theorem t165747_ok : checkTreeNode 12 85 13 [1,9,4,0,6,0,3,8,12,2,5] [] [] t165747 = true := by
  decide +kernel
def t165746 : CertTree := (.advance 1 3 t190801)
theorem t165746_ok : checkTreeNode 12 85 13 [1,9,4,0,6,12,3,8,0,2,5] [] [] t165746 = true := by
  dsimp only [t165746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190801_ok]
  decide +kernel
def t165745 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988)] [])
theorem t165745_ok : checkTreeNode 12 85 13 [1,9,4,12,6,0,3,8,0,2,5] [] [] t165745 = true := by
  decide +kernel
def t165744 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t165744_ok : checkTreeNode 12 85 13 [1,9,4,0,6,0,3,8,0,2,5] [12] [] t165744 = true := by
  decide +kernel
def t165553 : CertTree := (.conflictDup 0 3 7 9)
theorem t165553_ok : checkTreeNode 12 85 13 [1,9,6,0,8,3,0,4,12,2,5] [] [] t165553 = true := by
  decide +kernel
def t165552 : CertTree := (.conflictDup 0 3 6 8)
theorem t165552_ok : checkTreeNode 12 85 13 [1,9,6,0,8,3,12,4,0,2,5] [] [] t165552 = true := by
  decide +kernel
def t165551 : CertTree := (.dual 10002 [(204,p 0x172d282e59cc24e510720738c39c4),(204,p 0x5cb4a0890730839439c8),(1021,p 0x2e5a5044839839ca)] [])
theorem t165551_ok : checkTreeNode 12 85 13 [1,9,6,12,8,3,0,4,0,2,5] [] [] t165551 = true := by
  decide +kernel
def t165550 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165550_ok : checkTreeNode 12 85 13 [1,9,6,0,8,3,0,4,0,2,5] [12] [] t165550 = true := by
  decide +kernel
def t129320 : CertTree := (.branch false t165744 [(3,t165745),(5,t165746),(8,t165747)])
theorem t129320_ok : checkTreeNode 12 85 12 [1,9,4,0,6,0,3,8,0,2,5] [] [] t129320 = true := by
  dsimp only [t129320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165744_ok,t165745_ok,t165746_ok,t165747_ok]
  decide +kernel
def t129075 : CertTree := (.conflictDup 1 3 8 11)
theorem t129075_ok : checkTreeNode 12 85 12 [1,8,10,6,0,3,0,4,11,2,5] [] [] t129075 = true := by
  decide +kernel
def t129074 : CertTree := (.conflictDup 1 3 5 8)
theorem t129074_ok : checkTreeNode 12 85 12 [1,8,10,6,0,3,11,4,0,2,5] [] [] t129074 = true := by
  decide +kernel
def t129073 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t129073_ok : checkTreeNode 12 85 12 [1,8,10,6,11,3,0,4,0,2,5] [] [] t129073 = true := by
  decide +kernel
def t129072 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129072_ok : checkTreeNode 12 85 12 [1,8,10,6,0,3,0,4,0,2,5] [11] [] t129072 = true := by
  decide +kernel
def t129071 : CertTree := (.branch false t165550 [(3,t165551),(6,t165552),(8,t165553)])
theorem t129071_ok : checkTreeNode 12 85 12 [1,9,6,0,8,3,0,4,0,2,5] [] [] t129071 = true := by
  dsimp only [t129071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165550_ok,t165551_ok,t165552_ok,t165553_ok]
  decide +kernel
def t129070 : CertTree := (.conflictDup 4 6 8 10)
theorem t129070_ok : checkTreeNode 12 85 12 [1,8,6,0,10,3,0,4,11,2,5] [] [] t129070 = true := by
  decide +kernel
def t129069 : CertTree := (.conflictDup 0 3 6 8)
theorem t129069_ok : checkTreeNode 12 85 12 [1,8,6,0,10,3,11,4,0,2,5] [] [] t129069 = true := by
  decide +kernel
def t129068 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t129068_ok : checkTreeNode 12 85 12 [1,8,6,11,10,3,0,4,0,2,5] [] [] t129068 = true := by
  decide +kernel
def t129067 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129067_ok : checkTreeNode 12 85 12 [1,8,6,0,10,3,0,4,0,2,5] [11] [] t129067 = true := by
  decide +kernel
def t129066 : CertTree := (.conflictDup 0 3 7 9)
theorem t129066_ok : checkTreeNode 12 85 12 [1,8,6,10,0,3,0,4,11,2,5] [] [] t129066 = true := by
  decide +kernel
def t129065 : CertTree := (.conflictDup 0 3 6 8)
theorem t129065_ok : checkTreeNode 12 85 12 [1,8,6,10,0,3,11,4,0,2,5] [] [] t129065 = true := by
  decide +kernel
def t129064 : CertTree := (.conflictDup 1 3 4 6)
theorem t129064_ok : checkTreeNode 12 85 12 [1,8,6,10,11,3,0,4,0,2,5] [] [] t129064 = true := by
  decide +kernel
def t129063 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129063_ok : checkTreeNode 12 85 12 [1,8,6,10,0,3,0,4,0,2,5] [11] [] t129063 = true := by
  decide +kernel
def t91789 : CertTree := (.advance 6 8 t129320)
theorem t91789_ok : checkTreeNode 12 85 11 [1,9,4,0,6,0,3,8,0,2,5] [] [] t91789 = true := by
  dsimp only [t91789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129320_ok]
  decide +kernel
def t91788 : CertTree := (.conflictDup 1 3 8 10)
theorem t91788_ok : checkTreeNode 12 85 11 [1,8,4,0,6,0,3,0,10,2,5] [] [] t91788 = true := by
  decide +kernel
def t91787 : CertTree := (.conflictDup 0 3 6 8)
theorem t91787_ok : checkTreeNode 12 85 11 [1,8,4,0,6,0,3,10,0,2,5] [] [] t91787 = true := by
  decide +kernel
def t91786 : CertTree := (.conflictDup 0 3 5 7)
theorem t91786_ok : checkTreeNode 12 85 11 [1,8,4,0,6,10,3,0,0,2,5] [] [] t91786 = true := by
  decide +kernel
def t91785 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t91785_ok : checkTreeNode 12 85 11 [1,8,4,10,6,0,3,0,0,2,5] [] [] t91785 = true := by
  decide +kernel
def t91784 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t91784_ok : checkTreeNode 12 85 11 [1,8,4,0,6,0,3,0,0,2,5] [10] [] t91784 = true := by
  decide +kernel
def t91604 : CertTree := (.dual 8 [(1,p 0x1320e61a314824418820c2),(1,p 0x2239cc34629020c6)] [])
theorem t91604_ok : checkTreeNode 12 85 11 [1,8,0,6,0,3,0,4,10,2,5] [] [] t91604 = true := by
  decide +kernel
def t91603 : CertTree := (.dual 12 [(1,p 0x5cb4a05a4e2d2622414834518828c2)] [])
theorem t91603_ok : checkTreeNode 12 85 11 [1,8,0,6,0,3,10,4,0,2,5] [] [] t91603 = true := by
  decide +kernel
def t91602 : CertTree := (.dual 42 [(2,p 0x5cb4a0b96730839441c834618830c2),(2,p 0x2e5a5044839839ca2c418820c2),(1,p 0x172d282241cc24318818c2)] [])
theorem t91602_ok : checkTreeNode 12 85 11 [1,8,0,6,10,3,0,4,0,2,5] [] [] t91602 = true := by
  decide +kernel
def t91601 : CertTree := (.branch false t129072 [(4,t129073),(6,t129074),(8,t129075)])
theorem t91601_ok : checkTreeNode 12 85 11 [1,8,10,6,0,3,0,4,0,2,5] [] [] t91601 = true := by
  dsimp only [t91601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129072_ok,t129073_ok,t129074_ok,t129075_ok]
  decide +kernel
def t91600 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t91600_ok : checkTreeNode 12 85 11 [1,8,0,6,0,3,0,4,0,2,5] [10] [] t91600 = true := by
  decide +kernel
def t91599 : CertTree := (.advance 4 6 t129071)
theorem t91599_ok : checkTreeNode 12 85 11 [1,9,6,0,8,3,0,4,0,2,5] [] [] t91599 = true := by
  dsimp only [t91599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129071_ok]
  decide +kernel
def t91598 : CertTree := (.conflictDup 1 3 7 9)
theorem t91598_ok : checkTreeNode 12 85 11 [1,8,6,0,0,3,0,4,10,2,5] [] [] t91598 = true := by
  decide +kernel
def t91597 : CertTree := (.conflictDup 1 3 6 8)
theorem t91597_ok : checkTreeNode 12 85 11 [1,8,6,0,0,3,10,4,0,2,5] [] [] t91597 = true := by
  decide +kernel
def t91596 : CertTree := (.branch false t129067 [(3,t129068),(6,t129069),(8,t129070)])
theorem t91596_ok : checkTreeNode 12 85 11 [1,8,6,0,10,3,0,4,0,2,5] [] [] t91596 = true := by
  dsimp only [t91596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129067_ok,t129068_ok,t129069_ok,t129070_ok]
  decide +kernel
def t91595 : CertTree := (.branch false t129063 [(4,t129064),(6,t129065),(8,t129066)])
theorem t91595_ok : checkTreeNode 12 85 11 [1,8,6,10,0,3,0,4,0,2,5] [] [] t91595 = true := by
  dsimp only [t91595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129063_ok,t129064_ok,t129065_ok,t129066_ok]
  decide +kernel
def t91594 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t91594_ok : checkTreeNode 12 85 11 [1,8,6,0,0,3,0,4,0,2,5] [10] [] t91594 = true := by
  decide +kernel
def t55349 : CertTree := (.conflictDup 6 8 8 10)
theorem t55349_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,3,8,9,2,5] [] [] t55349 = true := by
  decide +kernel
def t55348 : CertTree := (.dual 50 [(2,p 0x2e5a502d271693111c83162882),(1,p 0x2e5a502d2716930f1c83122082),(7,p 0x14948910830e1882)] [])
theorem t55348_ok : checkTreeNode 12 85 10 [1,0,4,0,6,9,3,8,0,2,5] [] [] t55348 = true := by
  decide +kernel
def t55347 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t55347_ok : checkTreeNode 12 85 10 [1,0,4,9,6,0,3,8,0,2,5] [] [] t55347 = true := by
  decide +kernel
def t55346 : CertTree := (.advance 0 2 t91789)
theorem t55346_ok : checkTreeNode 12 85 10 [1,9,4,0,6,0,3,8,0,2,5] [] [] t55346 = true := by
  dsimp only [t55346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91789_ok]
  decide +kernel
def t55345 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55345_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,3,8,0,2,5] [9] [] t55345 = true := by
  decide +kernel
def t55344 : CertTree := (.branch false t91784 [(3,t91785),(5,t91786),(7,t91787),(8,t91788)])
theorem t55344_ok : checkTreeNode 12 85 10 [1,8,4,0,6,0,3,0,0,2,5] [] [] t55344 = true := by
  dsimp only [t55344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91784_ok,t91785_ok,t91786_ok,t91787_ok,t91788_ok]
  decide +kernel
def t55166 : CertTree := (.branch false t91600 [(2,t91601),(4,t91602),(6,t91603),(8,t91604)])
theorem t55166_ok : checkTreeNode 12 85 10 [1,8,0,6,0,3,0,4,0,2,5] [] [] t55166 = true := by
  dsimp only [t55166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91600_ok,t91601_ok,t91602_ok,t91603_ok,t91604_ok]
  decide +kernel
def t55165 : CertTree := (.conflictDup 4 6 8 10)
theorem t55165_ok : checkTreeNode 12 85 10 [1,0,6,0,8,3,0,4,9,2,5] [] [] t55165 = true := by
  decide +kernel
def t55164 : CertTree := (.dual 9995 [(333,p 0x5cb4a05a4e2d2616929120831e3882),(1000,p 0xb94940b14830e1882)] [])
theorem t55164_ok : checkTreeNode 12 85 10 [1,0,6,0,8,3,9,4,0,2,5] [] [] t55164 = true := by
  decide +kernel
def t55163 : CertTree := (.dual 80 [(1,p 0x5cb4a0b96730a39441c81ce31a3082),(4,p 0x2e5a5044839841ca1ce4122082),(7,p 0x172d282241cc1ce50e1882)] [])
theorem t55163_ok : checkTreeNode 12 85 10 [1,0,6,9,8,3,0,4,0,2,5] [] [] t55163 = true := by
  decide +kernel
def t55162 : CertTree := (.advance 0 2 t91599)
theorem t55162_ok : checkTreeNode 12 85 10 [1,9,6,0,8,3,0,4,0,2,5] [] [] t55162 = true := by
  dsimp only [t55162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91599_ok]
  decide +kernel
def t55161 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55161_ok : checkTreeNode 12 85 10 [1,0,6,0,8,3,0,4,0,2,5] [9] [] t55161 = true := by
  decide +kernel
def t55160 : CertTree := (.branch false t91594 [(3,t91595),(4,t91596),(6,t91597),(8,t91598)])
theorem t55160_ok : checkTreeNode 12 85 10 [1,8,6,0,0,3,0,4,0,2,5] [] [] t55160 = true := by
  dsimp only [t55160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91594_ok,t91595_ok,t91596_ok,t91597_ok,t91598_ok]
  decide +kernel
def t29592 : CertTree := (.dual 9998 [(882,p 0x5cb41c520c3c72906922082),(294,p 0x421034529048a1082),(2059,p 0x529438a1082)] [])
theorem t29592_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,3,0,8,2,5] [] [] t29592 = true := by
  decide +kernel
def t29591 : CertTree := (.dual 9999 [(556,p 0xb96940b49c5a4c4482907962882),(277,p 0xb96940b49c5a4c4482906922082),(1667,p 0x38a1082)] [])
theorem t29591_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,3,8,0,2,5] [] [] t29591 = true := by
  decide +kernel
def t29590 : CertTree := (.dual 10003 [(244,p 0xbae5a0e290610828841079a3082),(244,p 0xbae5a0e29061082884107962882),(244,p 0xbae5a0e25061082884107962882),(731,p 0x5c842048a1082),(1098,p 0xa1082)] [])
theorem t29590_ok : checkTreeNode 12 85 9 [1,0,0,4,8,6,3,0,0,2,5] [] [] t29590 = true := by
  decide +kernel
def t29589 : CertTree := (.dual 10002 [(1250,p 0xbaa520e21061e394814a3122082),(417,p 0x5d1210710830d14a4122082)] [])
theorem t29589_ok : checkTreeNode 12 85 9 [1,0,8,4,0,6,3,0,0,2,5] [] [] t29589 = true := by
  decide +kernel
def t29588 : CertTree := (.conflictDup 0 2 5 7)
theorem t29588_ok : checkTreeNode 12 85 9 [1,8,0,4,0,6,3,0,0,2,5] [] [] t29588 = true := by
  decide +kernel
def t29587 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t29587_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,3,0,0,2,5] [8] [] t29587 = true := by
  decide +kernel
def t29586 : CertTree := (.dual 10000 [(833,p 0x54a41c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t29586_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,3,0,8,2,5] [] [] t29586 = true := by
  decide +kernel
def t29585 : CertTree := (.branch false t55345 [(1,t55346),(3,t55347),(5,t55348),(8,t55349)])
theorem t29585_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,3,8,0,2,5] [] [] t29585 = true := by
  dsimp only [t29585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55345_ok,t55346_ok,t55347_ok,t55348_ok,t55349_ok]
  decide +kernel
def t29584 : CertTree := (.dual 10000 [(98,p 0xbae5a0e2d0616829120831e3882),(294,p 0xbae5a0e2d061482911c831a3082),(588,p 0x5d1210710830b10830e1882),(295,p 0x2e890838b10830e1882),(588,p 0x2e890838910830e1882)] [])
theorem t29584_ok : checkTreeNode 12 85 9 [1,0,4,0,6,8,3,0,0,2,5] [] [] t29584 = true := by
  decide +kernel
def t29583 : CertTree := (.dual 5001 [(469,p 0xbae520e44731439881cc3162882),(156,p 0x5d729071e398a18c4162882)] [])
theorem t29583_ok : checkTreeNode 12 85 9 [1,0,4,8,6,0,3,0,0,2,5] [] [] t29583 = true := by
  decide +kernel
def t29582 : CertTree := (.advance 0 2 t55344)
theorem t29582_ok : checkTreeNode 12 85 9 [1,8,4,0,6,0,3,0,0,2,5] [] [] t29582 = true := by
  dsimp only [t29582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55344_ok]
  decide +kernel
def t29581 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t29581_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,3,0,0,2,5] [8] [] t29581 = true := by
  decide +kernel
def t29492 : CertTree := (.dual 10000 [(161,p 0x2e51cc4482906922082),(1291,p 0x2241cc3c62904922082),(483,p 0x2239cc34629048a1082)] [])
theorem t29492_ok : checkTreeNode 12 85 9 [1,0,0,6,0,3,0,4,8,2,5] [] [] t29492 = true := by
  decide +kernel
def t29491 : CertTree := (.dual 10000 [(417,p 0xb96940b49c5a4c44829079a3082),(416,p 0xb96940b49c5a4c4482905922082),(1667,p 0x38a1082)] [])
theorem t29491_ok : checkTreeNode 12 85 9 [1,0,0,6,0,3,8,4,0,2,5] [] [] t29491 = true := by
  decide +kernel
def t29490 : CertTree := (.dual 9998 [(612,p 0xb96941728e610728839069a3082),(306,p 0xb96941120e60e72873906922082),(102,p 0x2e52503c739848a1082),(919,p 0x25290a1082)] [])
theorem t29490_ok : checkTreeNode 12 85 9 [1,0,0,6,8,3,0,4,0,2,5] [] [] t29490 = true := by
  decide +kernel
def t29489 : CertTree := (.dual 10003 [(278,p 0xb9694172ce622414820a31a3082),(1111,p 0x5cb4a0890730f18a4122082)] [])
theorem t29489_ok : checkTreeNode 12 85 9 [1,0,8,6,0,3,0,4,0,2,5] [] [] t29489 = true := by
  decide +kernel
def t29488 : CertTree := (.advance 0 2 t55166)
theorem t29488_ok : checkTreeNode 12 85 9 [1,8,0,6,0,3,0,4,0,2,5] [] [] t29488 = true := by
  dsimp only [t29488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55166_ok]
  decide +kernel
def t29487 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t29487_ok : checkTreeNode 12 85 9 [1,0,0,6,0,3,0,4,0,2,5] [8] [] t29487 = true := by
  decide +kernel
def t29486 : CertTree := (.dual 48 [(2,p 0x2e49cc44f1883162882),(1,p 0x2641cc3cd1483122082),(2,p 0x2241cc3cd1083122082),(3,p 0x88e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t29486_ok : checkTreeNode 12 85 9 [1,0,6,0,0,3,0,4,8,2,5] [] [] t29486 = true := by
  decide +kernel
def t29485 : CertTree := (.dual 10001 [(263,p 0xb96940b49c5a4c4511c831a3082),(395,p 0xb96940b49c524c44f1883122082),(1250,p 0x525234910830e1882)] [])
theorem t29485_ok : checkTreeNode 12 85 9 [1,0,6,0,0,3,8,4,0,2,5] [] [] t29485 = true := by
  decide +kernel
def t29484 : CertTree := (.branch false t55161 [(1,t55162),(3,t55163),(6,t55164),(8,t55165)])
theorem t29484_ok : checkTreeNode 12 85 9 [1,0,6,0,8,3,0,4,0,2,5] [] [] t29484 = true := by
  dsimp only [t29484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55161_ok,t55162_ok,t55163_ok,t55164_ok,t55165_ok]
  decide +kernel
def t29483 : CertTree := (.dual 10002 [(357,p 0xb9694172ce62241481ca31a3082),(357,p 0x5cb4a0890730f18a4122082),(715,p 0x5ca4a0890730d18a4122082)] [])
theorem t29483_ok : checkTreeNode 12 85 9 [1,0,6,8,0,3,0,4,0,2,5] [] [] t29483 = true := by
  decide +kernel
def t29482 : CertTree := (.advance 0 2 t55160)
theorem t29482_ok : checkTreeNode 12 85 9 [1,8,6,0,0,3,0,4,0,2,5] [] [] t29482 = true := by
  dsimp only [t29482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55160_ok]
  decide +kernel
def t29481 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t29481_ok : checkTreeNode 12 85 9 [1,0,6,0,0,3,0,4,0,2,5] [8] [] t29481 = true := by
  decide +kernel
def t15078 : CertTree := (.branch false t29587 [(1,t29588),(2,t29589),(4,t29590),(7,t29591),(8,t29592)])
theorem t15078_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,3,0,0,2,5] [] [] t15078 = true := by
  dsimp only [t15078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29587_ok,t29588_ok,t29589_ok,t29590_ok,t29591_ok,t29592_ok]
  decide +kernel
def t15077 : CertTree := (.branch false t29581 [(1,t29582),(3,t29583),(5,t29584),(7,t29585),(8,t29586)])
theorem t15077_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,3,0,0,2,5] [] [] t15077 = true := by
  dsimp only [t15077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29581_ok,t29582_ok,t29583_ok,t29584_ok,t29585_ok,t29586_ok]
  decide +kernel
def t15076 : CertTree := (.dual 8 [(1,p 0x54941c78e628b14830e1882),(1,p 0x4c841c78e628b14830e1882)] [])
theorem t15076_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,3,0,7,2,6] [] [] t15076 = true := by
  decide +kernel
def t15075 : CertTree := (.dual 10001 [(811,p 0xb96940b49c990628f1883162882),(270,p 0xb96940949c890628b14830e1882),(135,p 0xd18c50a1082),(1081,p 0xa1082)] [])
theorem t15075_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,3,7,0,2,6] [] [] t15075 = true := by
  decide +kernel
def t15074 : CertTree := (.dual 10000 [(51,p 0xbae5a0e2d0616829520831e3882),(306,p 0xbae5a0e2d0616829120831e3882),(51,p 0xbae5a0e2d061682911c831a3082),(51,p 0xba2420e18840e1882),(1157,p 0xba2420e14840e1882),(51,p 0x2e421014840a1082),(136,p 0x421010840a1082)] [])
theorem t15074_ok : checkTreeNode 12 85 8 [1,0,4,0,5,7,3,0,0,2,6] [] [] t15074 = true := by
  decide +kernel
def t15073 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t15073_ok : checkTreeNode 12 85 8 [1,0,4,7,5,0,3,0,0,2,6] [] [] t15073 = true := by
  decide +kernel
def t15072 : CertTree := (.conflictDup 0 2 9 11)
theorem t15072_ok : checkTreeNode 12 85 8 [1,7,4,0,5,0,3,0,0,2,6] [] [] t15072 = true := by
  decide +kernel
def t15071 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t15071_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,3,0,0,2,6] [7] [] t15071 = true := by
  decide +kernel
def t15014 : CertTree := (.branch false t29487 [(1,t29488),(2,t29489),(4,t29490),(6,t29491),(8,t29492)])
theorem t15014_ok : checkTreeNode 12 85 8 [1,0,0,6,0,3,0,4,0,2,5] [] [] t15014 = true := by
  dsimp only [t15014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29487_ok,t29488_ok,t29489_ok,t29490_ok,t29491_ok,t29492_ok]
  decide +kernel
def t15013 : CertTree := (.branch false t29481 [(1,t29482),(3,t29483),(4,t29484),(6,t29485),(8,t29486)])
theorem t15013_ok : checkTreeNode 12 85 8 [1,0,6,0,0,3,0,4,0,2,5] [] [] t15013 = true := by
  dsimp only [t15013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29481_ok,t29482_ok,t29483_ok,t29484_ok,t29485_ok,t29486_ok]
  decide +kernel
def t7086 : CertTree := (.dual 10000 [(1111,p 0xb9683913c72905922082),(556,p 0xf2c529048a1082),(1111,p 0x34529438a1082)] [])
theorem t7086_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,3,0,6,2,5] [] [] t7086 = true := by
  decide +kernel
def t7085 : CertTree := (.dual 10004 [(741,p 0x172d281693934472906962882),(92,p 0x172d281693934472905922082),(186,p 0x172d281693913c62905922082),(648,p 0x631838a1082),(555,p 0xa1082)] [])
theorem t7085_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,3,6,0,2,5] [] [] t7085 = true := by
  decide +kernel
def t7084 : CertTree := (.advance 9 11 t15078)
theorem t7084_ok : checkTreeNode 12 85 7 [1,0,0,4,0,6,3,0,0,2,5] [] [] t7084 = true := by
  dsimp only [t7084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15078_ok]
  decide +kernel
def t7083 : CertTree := (.dual 20 [(1,p 0x175cb41c89062883107962882),(1,p 0x175cb41c88e62873105962882),(1,p 0x525218c60a1082),(1,p 0x18c60a1082)] [])
theorem t7083_ok : checkTreeNode 12 85 7 [1,0,0,4,6,0,3,0,0,2,5] [] [] t7083 = true := by
  decide +kernel
def t7082 : CertTree := (.dual 50 [(1,p 0x175cb41caa239481ca3162882),(2,p 0x175cb41c9a239481ca3162882),(1,p 0x175cb41c99e39481ca3162882),(3,p 0x2e890838f14a5122082)] [])
theorem t7082_ok : checkTreeNode 12 85 7 [1,0,6,4,0,0,3,0,0,2,5] [] [] t7082 = true := by
  decide +kernel
def t7081 : CertTree := (.conflictDup 0 2 9 11)
theorem t7081_ok : checkTreeNode 12 85 7 [1,6,0,4,0,0,3,0,0,2,5] [] [] t7081 = true := by
  decide +kernel
def t7080 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t7080_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,3,0,0,2,5] [6] [] t7080 = true := by
  decide +kernel
def t7079 : CertTree := (.dual 10002 [(268,p 0xb96839544f1c83162882),(357,p 0xb9683913cd1483122082),(357,p 0xa90838f3cb14830e1882),(714,p 0x890838f34b10830e1882),(358,p 0x890838f34910830e1882)] [])
theorem t7079_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,3,0,6,2,5] [] [] t7079 = true := by
  decide +kernel
def t7078 : CertTree := (.dual 10002 [(556,p 0x172d2816939344f1883162882),(555,p 0x172d2814939144b1483122082),(556,p 0x3cb10840e1882)] [])
theorem t7078_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,3,6,0,2,5] [] [] t7078 = true := by
  decide +kernel
def t7077 : CertTree := (.dual 10000 [(588,p 0x175cb41c520c44f1c83162882),(98,p 0x1744841c420c3cb1483122082),(294,p 0x1744841c420c3c910830e1882),(98,p 0xba2420e3c910830e1882),(491,p 0xba2420e34910830e1882),(294,p 0xaa2420e2c910830e1882)] [])
theorem t7077_ok : checkTreeNode 12 85 7 [1,0,4,0,0,6,3,0,0,2,5] [] [] t7077 = true := by
  decide +kernel
def t7076 : CertTree := (.advance 9 11 t15077)
theorem t7076_ok : checkTreeNode 12 85 7 [1,0,4,0,6,0,3,0,0,2,5] [] [] t7076 = true := by
  dsimp only [t7076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15077_ok]
  decide +kernel
def t7075 : CertTree := (.dual 50 [(1,p 0x175cb41caa239481ca3162882),(2,p 0x175cb41c9a239481ca3162882),(1,p 0x175cb41c99e39481ca3162882),(3,p 0x2e890838f14a5122082)] [])
theorem t7075_ok : checkTreeNode 12 85 7 [1,0,4,6,0,0,3,0,0,2,5] [] [] t7075 = true := by
  decide +kernel
def t7074 : CertTree := (.conflictDup 0 2 9 11)
theorem t7074_ok : checkTreeNode 12 85 7 [1,6,4,0,0,0,3,0,0,2,5] [] [] t7074 = true := by
  decide +kernel
def t7073 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t7073_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,3,0,0,2,5] [6] [] t7073 = true := by
  decide +kernel
def t7072 : CertTree := (.branch false t15071 [(1,t15072),(3,t15073),(5,t15074),(7,t15075),(8,t15076)])
theorem t7072_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,3,0,0,2,6] [] [] t7072 = true := by
  dsimp only [t7072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15071_ok,t15072_ok,t15073_ok,t15074_ok,t15075_ok,t15076_ok]
  decide +kernel
def t7071 : CertTree := (.dual 10000 [(117,p 0x5cb5a85ad25cb41c990628f1c83162882),(430,p 0x5cb5a85ad25cb41c990628f1883162882),(117,p 0x5cb5a85ad25cb41c890628f1883162882),(78,p 0x5cb5a85ad25cb41c88e628b1483122082),(860,p 0x5cb5a85ad244841c78c628910830e1882),(195,p 0xb96b51121070e630910830e1882),(3203,p 0x5ad6)] [])
theorem t7071_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,3,0,6,2,0] [] [] t7071 = true := by
  decide +kernel
def t7070 : CertTree := (.dual 9998 [(526,p 0x5cb5a8b96940b49c990628f1883162882),(181,p 0x5cb5a8b96940b49c990628b1483162882),(115,p 0x5cb5a8b96940b49c990628b1483122082),(181,p 0x5cb5a8b96940b49c890628b1483122082),(148,p 0x2e5ad4252910630910830e1882),(148,p 0x5cb5a8418c10840e1882),(543,p 0x5cb5a8318c10840a1082),(148,p 0x2e5ad418c60a1082)] [])
theorem t7070_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,3,6,0,2,0] [] [] t7070 = true := by
  decide +kernel
def t7069 : CertTree := (.dual 9998 [(294,p 0x5cb5a8bae5a0e29061482911c831a3082),(294,p 0x5cb5a8bae520e250612828f18831a3082),(294,p 0x5cb5a8ba6420e18840e1882),(294,p 0x172d6a2e4a1018840e1882),(883,p 0xb96b51321080a1082),(882,p 0x5ad6)] [])
theorem t7069_ok : checkTreeNode 12 85 7 [1,0,4,0,5,6,3,0,0,2,0] [] [] t7069 = true := by
  decide +kernel
def t7068 : CertTree := (.dual 48 [(2,p 0x5cb5a8bae5a0e4c8314398818c3162882),(1,p 0x2e5ad45d7250722398a18c4122082),(2,p 0x2e5ad45d7210722398a18c4122082),(3,p 0x172d6a2e890838f18c50e1882),(1,p 0x5cb5a8421018c60a1082),(15,p 0x5ad6)] [])
theorem t7068_ok : checkTreeNode 12 85 7 [1,0,4,6,5,0,3,0,0,2,0] [] [] t7068 = true := by
  decide +kernel
def t7067 : CertTree := (.dual 10000 [(833,p 0x5cb5a8bae5a0e44831478a41852082902),(834,p 0x5cb5a8ba2420e3c73142908)] [])
theorem t7067_ok : checkTreeNode 12 85 7 [1,6,4,0,5,0,3,0,0,2,0] [] [] t7067 = true := by
  decide +kernel
def t7066 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c990628f1883162882),(1,p 0xb96b5175c941c88e628d1483122082),(2,p 0xb96b5175c841c88e628d1083122082),(3,p 0x2e5ad45d121071e318a14840e1882),(1,p 0xb96b508420318c10840a1082),(15,p 0x5ad6)] [])
theorem t7066_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,3,0,0,2,0] [6] [] t7066 = true := by
  decide +kernel
def t7052 : CertTree := (.dual 48 [(2,p 0x5c939889e6962882),(1,p 0x4c839879a5922082),(2,p 0x44839879a4922082),(3,p 0x44739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t7052_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,0,4,6,2,5] [] [] t7052 = true := by
  decide +kernel
def t7051 : CertTree := (.dual 9998 [(833,p 0x172d2816938b49889e6922082),(2500,p 0x59238a1082)] [])
theorem t7051_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,6,4,0,2,5] [] [] t7051 = true := by
  decide +kernel
def t7050 : CertTree := (.dual 10003 [(556,p 0x172d282241cc20e51a6922082),(1111,p 0x172d282241cc20e51a58e1882),(1111,p 0xa1082)] [])
theorem t7050_ok : checkTreeNode 12 85 7 [1,0,0,0,6,3,0,4,0,2,5] [] [] t7050 = true := by
  decide +kernel
def t7049 : CertTree := (.advance 9 11 t15014)
theorem t7049_ok : checkTreeNode 12 85 7 [1,0,0,6,0,3,0,4,0,2,5] [] [] t7049 = true := by
  dsimp only [t7049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15014_ok]
  decide +kernel
def t7048 : CertTree := (.advance 9 11 t15013)
theorem t7048_ok : checkTreeNode 12 85 7 [1,0,6,0,0,3,0,4,0,2,5] [] [] t7048 = true := by
  dsimp only [t7048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15013_ok]
  decide +kernel
def t7047 : CertTree := (.conflictDup 0 2 9 11)
theorem t7047_ok : checkTreeNode 12 85 7 [1,6,0,0,0,3,0,4,0,2,5] [] [] t7047 = true := by
  decide +kernel
def t7046 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t7046_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,0,4,0,2,5] [6] [] t7046 = true := by
  decide +kernel
def t2759 : CertTree := (.branch false t7080 [(1,t7081),(2,t7082),(4,t7083),(5,t7084),(7,t7085),(8,t7086)])
theorem t2759_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,3,0,0,2,5] [] [] t2759 = true := by
  dsimp only [t2759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7080_ok,t7081_ok,t7082_ok,t7083_ok,t7084_ok,t7085_ok,t7086_ok]
  decide +kernel
def t2758 : CertTree := (.dual 9999 [(435,p 0xb96b50b5a4b9683913c72905922082),(869,p 0xb96b50b5a4b9283913c62905922082),(870,p 0x172d6a16b48f2c529038a1082),(217,p 0x172d6a0a1082)] [])
theorem t2758_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,3,0,5,2,0] [] [] t2758 = true := by
  decide +kernel
def t2757 : CertTree := (.dual 10000 [(682,p 0xb96b5172d281693934472906962882),(227,p 0xb96b5172d281493913c62905922082),(227,p 0xb96b51729281293913c62904922082),(228,p 0xb96b50731838a1082)] [])
theorem t2757_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,3,5,0,2,0] [] [] t2757 = true := by
  decide +kernel
def t2756 : CertTree := (.dual 10002 [(278,p 0xb96b5175cb41c520c4472905922082),(1111,p 0xb96b51754941c420c3c72905922082),(139,p 0xb96b50a4a438a1082),(694,p 0x172d6a0a1082)] [])
theorem t2756_ok : checkTreeNode 12 85 6 [1,0,0,4,0,5,3,0,0,2,0] [] [] t2756 = true := by
  decide +kernel
def t2755 : CertTree := (.dual 10000 [(837,p 0xb96b5175cb41c99062873106962882),(44,p 0xb96b51754a41c78e62873105962882),(176,p 0xb96b5174c841c78e62873105922082),(309,p 0x5cb5a8525218c60a1082)] [])
theorem t2755_ok : checkTreeNode 12 85 6 [1,0,0,4,5,0,3,0,0,2,0] [] [] t2755 = true := by
  decide +kernel
def t2754 : CertTree := (.dual 10001 [(60,p 0xb96b5175c941c89e39481ca3162882),(181,p 0xb96b5175c941c89e39481ca3122082),(964,p 0xb96b5175c941c89e314814a3122082),(60,p 0xb96b51754941c89e314814a3122082),(181,p 0xb96b5174c841c89e314814a3122082),(120,p 0x5cb5a8ba2420e3cd14a4122082),(121,p 0x172d6a26890838f14a50e1882)] [])
theorem t2754_ok : checkTreeNode 12 85 6 [1,0,5,4,0,0,3,0,0,2,0] [] [] t2754 = true := by
  decide +kernel
def t2753 : CertTree := (.dual 8 [(1,p 0xb96b5175ca41c89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t2753_ok : checkTreeNode 12 85 6 [1,5,0,4,0,0,3,0,0,2,0] [] [] t2753 = true := by
  decide +kernel
def t2752 : CertTree := (.dual 48 [(2,p 0x172d6a2eb9683934472906962882),(1,p 0x172d6a2eb9283913c62905922082),(2,p 0x172d6a2eb9083913c62904922082),(3,p 0x172d6a2e890838f34529038e1882),(1,p 0x172d6a10840d14a50a1082),(15,p 0x5ad6)] [])
theorem t2752_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,3,0,0,2,0] [5] [] t2752 = true := by
  decide +kernel
def t2751 : CertTree := (.branch false t7073 [(1,t7074),(3,t7075),(4,t7076),(5,t7077),(7,t7078),(8,t7079)])
theorem t2751_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,3,0,0,2,5] [] [] t2751 = true := by
  dsimp only [t2751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7073_ok,t7074_ok,t7075_ok,t7076_ok,t7077_ok,t7078_ok,t7079_ok]
  decide +kernel
def t2750 : CertTree := (.dual 10000 [(68,p 0xb96b50b5a4b96839754f1c83162882),(274,p 0xb96b50b5a4b9683953cf1c83162882),(754,p 0xb96b50b5a4b94838f3cb1483122082),(685,p 0x2e5ad42d6910840f2c910830e1882),(1575,p 0x172d6a1a294a)] [])
theorem t2750_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,3,0,5,2,0] [] [] t2750 = true := by
  decide +kernel
def t2749 : CertTree := (.dual 9998 [(526,p 0xb96b5172d2816939344f1883162882),(181,p 0xb96b5172d2816939344b1483162882),(115,p 0xb96b5172d2816939344b1483122082),(181,p 0xb96b5172d2816939144b1483122082),(148,p 0x172d6a1294912c910830e1882),(148,p 0x2e5ad444b10840e1882),(543,p 0x2e5ad434b10840a1082),(148,p 0xb96b50d14a50a1082)] [])
theorem t2749_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,3,5,0,2,0] [] [] t2749 = true := by
  decide +kernel
def t2748 : CertTree := (.dual 10000 [(625,p 0xb96b5175cb41c5a0c44f1c83162882),(312,p 0xb96b51544841c420c34910830e1882),(938,p 0x172d6a2a421034910830e1882)] [])
theorem t2748_ok : checkTreeNode 12 85 6 [1,0,4,0,0,5,3,0,0,2,0] [] [] t2748 = true := by
  decide +kernel
def t2747 : CertTree := (.branch false t7066 [(1,t7067),(3,t7068),(5,t7069),(7,t7070),(8,t7071),(10,t7072)])
theorem t2747_ok : checkTreeNode 12 85 6 [1,0,4,0,5,0,3,0,0,2,0] [] [] t2747 = true := by
  dsimp only [t2747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7066_ok,t7067_ok,t7068_ok,t7069_ok,t7070_ok,t7071_ok,t7072_ok]
  decide +kernel
def t2746 : CertTree := (.dual 10001 [(60,p 0xb96b5175c941c89e39481ca3162882),(181,p 0xb96b5175c941c89e39481ca3122082),(964,p 0xb96b5175c941c89e314814a3122082),(60,p 0xb96b51754941c89e314814a3122082),(181,p 0xb96b5174c841c89e314814a3122082),(120,p 0x5cb5a8ba2420e3cd14a4122082),(121,p 0x172d6a26890838f14a50e1882)] [])
theorem t2746_ok : checkTreeNode 12 85 6 [1,0,4,5,0,0,3,0,0,2,0] [] [] t2746 = true := by
  decide +kernel
def t2745 : CertTree := (.dual 10000 [(526,p 0xb96b5175cb41c9a278c41852082902),(527,p 0xb96b51744841c79a58841842082102),(1579,p 0xb96b51544841c7962108),(2631,p 0x5ad6)] [])
theorem t2745_ok : checkTreeNode 12 85 6 [1,5,4,0,0,0,3,0,0,2,0] [] [] t2745 = true := by
  decide +kernel
def t2744 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96839344f1883162882),(1,p 0x172d6a2eb9283913cd1483122082),(2,p 0x172d6a2eb9083913cd1083122082),(3,p 0x5cb5a8ba2420e3cd14840e1882),(1,p 0x5cb5a8421034b10840a1082),(15,p 0x5ad6)] [])
theorem t2744_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,3,0,0,2,0] [5] [] t2744 = true := by
  decide +kernel
def t2734 : CertTree := (.branch false t7046 [(1,t7047),(2,t7048),(3,t7049),(4,t7050),(6,t7051),(8,t7052)])
theorem t2734_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,0,4,0,2,5] [] [] t2734 = true := by
  dsimp only [t2734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7046_ok,t7047_ok,t7048_ok,t7049_ok,t7050_ok,t7051_ok,t7052_ok]
  decide +kernel
def t2733 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05c939889e6962882),(1,p 0xb96b50b5a45ad04c839879a5922082),(2,p 0xb96b50b5a45ad044839879a4922082),(3,p 0x5cb5a85ad244739869638e1882),(1,p 0x172d6a0e738b10840a1082),(15,p 0x5ad6)] [])
theorem t2733_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,0,4,5,2,0] [] [] t2733 = true := by
  decide +kernel
def t2732 : CertTree := (.dual 9998 [(526,p 0xb96b5172d2816938949889e6962882),(181,p 0xb96b5172d281693894988965962882),(115,p 0xb96b5172d281693894988965922082),(181,p 0x5cb5a8b96940b49c8965922082),(148,p 0xb96b5094a459248e1882),(148,p 0x5cb5a859238e1882),(543,p 0xb96b50b10840a1082),(148,p 0x2e5ad414a50a1082)] [])
theorem t2732_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,5,4,0,2,0] [] [] t2732 = true := by
  decide +kernel
def t2731 : CertTree := (.dual 9999 [(458,p 0xb96b5172d282e59cc2ce52269a3082),(108,p 0xb96b5172d282a41cc20e52269a3082),(377,p 0x5cb5a8b9694111ce61a58e1882),(95,p 0x172d6a1638a1082),(1226,p 0x5cb5a838a1082),(94,p 0x172d6a0a1082)] [])
theorem t2731_ok : checkTreeNode 12 85 6 [1,0,0,0,5,3,0,4,0,2,0] [] [] t2731 = true := by
  decide +kernel
def t2730 : CertTree := (.dual 10002 [(147,p 0xb96b5172d282e59cc44829069a3082),(147,p 0xb96b5172d282a51cc44829069a3082),(147,p 0xb96b5172d282a51cc4482906922082),(883,p 0xb96b5172d282241cc3c62904922082)] [])
theorem t2730_ok : checkTreeNode 12 85 6 [1,0,0,5,0,3,0,4,0,2,0] [] [] t2730 = true := by
  decide +kernel
def t2729 : CertTree := (.dual 16 [(2,p 0xb96b5172d282241cc44d1483122082),(1,p 0xb96b51529282241cc34910830e1882)] [])
theorem t2729_ok : checkTreeNode 12 85 6 [1,0,5,0,0,3,0,4,0,2,0] [] [] t2729 = true := by
  decide +kernel
def t2728 : CertTree := (.dual 10002 [(1667,p 0xb96b5172d282241cc44d24418820c2),(3333,p 0x5ad6)] [])
theorem t2728_ok : checkTreeNode 12 85 6 [1,5,0,0,0,3,0,4,0,2,0] [] [] t2728 = true := by
  decide +kernel
def t2727 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505c939889e6962882),(1,p 0x172d6a2e5a504c839879a5922082),(2,p 0x172d6a2e5a5044839879a4922082),(3,p 0x5cb5a85a5244739869638e1882),(1,p 0x172d6a0e738b10840a1082),(15,p 0x5ad6)] [])
theorem t2727_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,0,4,0,2,0] [5] [] t2727 = true := by
  decide +kernel
def t832 : CertTree := (.branch false t2752 [(1,t2753),(2,t2754),(4,t2755),(5,t2756),(7,t2757),(8,t2758),(10,t2759)])
theorem t832_ok : checkTreeNode 12 85 5 [1,0,0,4,0,0,3,0,0,2,0] [] [] t832 = true := by
  dsimp only [t832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2752_ok,t2753_ok,t2754_ok,t2755_ok,t2756_ok,t2757_ok,t2758_ok,t2759_ok]
  decide +kernel
def t831 : CertTree := (.branch false t2744 [(1,t2745),(3,t2746),(4,t2747),(5,t2748),(7,t2749),(8,t2750),(10,t2751)])
theorem t831_ok : checkTreeNode 12 85 5 [1,0,4,0,0,0,3,0,0,2,0] [] [] t831 = true := by
  dsimp only [t831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2744_ok,t2745_ok,t2746_ok,t2747_ok,t2748_ok,t2749_ok,t2750_ok,t2751_ok]
  decide +kernel
def t829 : CertTree := (.dual 48 [(2,p 0x2e5ad45d72d072689e6962882),(1,p 0x2e5ad45d725072279a5922082),(2,p 0x2e5ad45d721072279a4922082),(3,p 0x2e5ad45d121071e69638e1882),(1,p 0x5cb5a8421034b10840a1082),(15,p 0x5ad6)] [])
theorem t829_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,3,0,0,2,0] [4] [] t829 = true := by
  decide +kernel
def t827 : CertTree := (.dual 10004 [(455,p 0x172d6a16b49754a39879e6922082),(454,p 0x172d6a16b4953c739869a48e1882),(455,p 0x172d6a16b4953c739869648e1882),(151,p 0x172d6a16b4953c739869248a1082),(758,p 0x172d6a16b4933c739869248a1082),(151,p 0x172d6a16b4933c739869238a1082),(303,p 0x172d6a16b4913c739869238a1082),(152,p 0x172d6a16b4913c739859238a1082),(303,p 0x5cb5a85ad23c739859238a1082)] [])
theorem t827_ok : checkTreeNode 12 85 5 [1,0,0,0,0,3,0,0,4,2,0] [] [] t827 = true := by
  decide +kernel
def t826 : CertTree := (.branch false t2727 [(1,t2728),(2,t2729),(3,t2730),(4,t2731),(6,t2732),(8,t2733),(10,t2734)])
theorem t826_ok : checkTreeNode 12 85 5 [1,0,0,0,0,3,0,4,0,2,0] [] [] t826 = true := by
  dsimp only [t826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2727_ok,t2728_ok,t2729_ok,t2730_ok,t2731_ok,t2732_ok,t2733_ok,t2734_ok]
  decide +kernel
end Pure12L85
