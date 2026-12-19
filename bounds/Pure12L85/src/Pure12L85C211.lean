import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211143 : CertTree := (.conflictDup 1 4 7 11)
theorem t211143_ok : checkTreeNode 12 85 19 [1,10,6,14,8,13,2,18,5,4,3] [] [] t211143 = true := by
  decide +kernel
def t211142 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t211142_ok : checkTreeNode 12 85 19 [1,10,6,14,8,13,2,0,5,4,3] [18] [] t211142 = true := by
  decide +kernel
def t210953 : CertTree := (.branch false t211142 [(7,t211143)])
theorem t210953_ok : checkTreeNode 12 85 18 [1,10,6,14,8,13,2,0,5,4,3] [] [] t210953 = true := by
  dsimp only [t210953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211142_ok,t211143_ok]
  decide +kernel
def t210293 : CertTree := (.advance 0 3 t210953)
theorem t210293_ok : checkTreeNode 12 85 17 [1,10,6,14,8,13,2,0,5,4,3] [] [] t210293 = true := by
  dsimp only [t210293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210953_ok]
  decide +kernel
def t208609 : CertTree := (.advance 1 3 t210293)
theorem t208609_ok : checkTreeNode 12 85 16 [1,10,6,14,8,13,2,0,5,4,3] [] [] t208609 = true := by
  dsimp only [t208609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210293_ok]
  decide +kernel
def t202855 : CertTree := (.conflictDup 4 6 7 9)
theorem t202855_ok : checkTreeNode 12 85 15 [1,0,6,10,8,11,2,14,5,4,3] [] [] t202855 = true := by
  decide +kernel
def t202854 : CertTree := (.conflictDup 0 3 4 7)
theorem t202854_ok : checkTreeNode 12 85 15 [1,14,6,10,8,11,2,0,5,4,3] [] [] t202854 = true := by
  decide +kernel
def t202853 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t202853_ok : checkTreeNode 12 85 15 [1,0,6,10,8,11,2,0,5,4,3] [14] [] t202853 = true := by
  decide +kernel
def t202852 : CertTree := (.conflictDup 4 7 7 10)
theorem t202852_ok : checkTreeNode 12 85 15 [1,10,6,0,8,13,2,14,5,4,3] [] [] t202852 = true := by
  decide +kernel
def t202851 : CertTree := (.advance 5 7 t208609)
theorem t202851_ok : checkTreeNode 12 85 15 [1,10,6,14,8,13,2,0,5,4,3] [] [] t202851 = true := by
  dsimp only [t202851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208609_ok]
  decide +kernel
def t202850 : CertTree := (.dual 48 [(2,p 0x172d0712830841478c41852082902),(1,p 0xb92838841868a41842082102),(2,p 0xb90838841868841842082102),(3,p 0x44841c2908),(1,p 0x84202108)] [])
theorem t202850_ok : checkTreeNode 12 85 15 [1,10,6,0,8,13,2,0,5,4,3] [14] [] t202850 = true := by
  decide +kernel
def t202849 : CertTree := (.conflictDup 2 4 7 9)
theorem t202849_ok : checkTreeNode 12 85 15 [1,10,6,13,8,0,2,14,5,4,3] [] [] t202849 = true := by
  decide +kernel
def t202848 : CertTree := (.conflictDup 1 3 5 7)
theorem t202848_ok : checkTreeNode 12 85 15 [1,10,6,13,8,14,2,0,5,4,3] [] [] t202848 = true := by
  decide +kernel
def t202847 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t202847_ok : checkTreeNode 12 85 15 [1,10,6,13,8,0,2,0,5,4,3] [14] [] t202847 = true := by
  decide +kernel
def t202846 : CertTree := (.conflictDup 1 3 7 9)
theorem t202846_ok : checkTreeNode 12 85 15 [1,8,12,11,5,0,2,14,6,4,3] [] [] t202846 = true := by
  decide +kernel
def t202845 : CertTree := (.conflictDup 3 5 5 7)
theorem t202845_ok : checkTreeNode 12 85 15 [1,8,12,11,5,14,2,0,6,4,3] [] [] t202845 = true := by
  decide +kernel
def t202844 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t202844_ok : checkTreeNode 12 85 15 [1,8,12,11,5,0,2,0,6,4,3] [14] [] t202844 = true := by
  decide +kernel
def t202843 : CertTree := (.conflictDup 0 3 7 9)
theorem t202843_ok : checkTreeNode 12 85 15 [1,8,11,12,5,0,2,14,6,4,3] [] [] t202843 = true := by
  decide +kernel
def t202842 : CertTree := (.conflictDup 1 3 4 6)
theorem t202842_ok : checkTreeNode 12 85 15 [1,8,11,12,5,14,2,0,6,4,3] [] [] t202842 = true := by
  decide +kernel
def t202841 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t202841_ok : checkTreeNode 12 85 15 [1,8,11,12,5,0,2,0,6,4,3] [14] [] t202841 = true := by
  decide +kernel
def t202840 : CertTree := (.conflictDup 0 4 7 11)
theorem t202840_ok : checkTreeNode 12 85 15 [1,9,13,6,5,0,2,14,8,4,3] [] [] t202840 = true := by
  decide +kernel
def t202839 : CertTree := (.conflictDup 2 4 4 6)
theorem t202839_ok : checkTreeNode 12 85 15 [1,9,13,6,5,14,2,0,8,4,3] [] [] t202839 = true := by
  decide +kernel
def t202838 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t202838_ok : checkTreeNode 12 85 15 [1,9,13,6,5,0,2,0,8,4,3] [14] [] t202838 = true := by
  decide +kernel
def t189566 : CertTree := (.conflictDup 1 3 7 9)
theorem t189566_ok : checkTreeNode 12 85 14 [1,10,8,0,6,0,2,13,5,4,3] [] [] t189566 = true := by
  decide +kernel
def t189565 : CertTree := (.conflictDup 0 3 4 6)
theorem t189565_ok : checkTreeNode 12 85 14 [1,10,8,0,6,13,2,0,5,4,3] [] [] t189565 = true := by
  decide +kernel
def t189564 : CertTree := (.conflictDup 0 3 3 5)
theorem t189564_ok : checkTreeNode 12 85 14 [1,10,8,13,6,0,2,0,5,4,3] [] [] t189564 = true := by
  decide +kernel
def t189563 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t189563_ok : checkTreeNode 12 85 14 [1,10,8,0,6,0,2,0,5,4,3] [13] [] t189563 = true := by
  decide +kernel
def t189562 : CertTree := (.branch false t202853 [(1,t202854),(7,t202855)])
theorem t189562_ok : checkTreeNode 12 85 14 [1,0,6,10,8,11,2,0,5,4,3] [] [] t189562 = true := by
  dsimp only [t189562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202853_ok,t202854_ok,t202855_ok]
  decide +kernel
def t189561 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t189561_ok : checkTreeNode 12 85 14 [1,10,6,0,8,0,2,13,5,4,3] [] [] t189561 = true := by
  decide +kernel
def t189560 : CertTree := (.branch false t202850 [(3,t202851),(7,t202852)])
theorem t189560_ok : checkTreeNode 12 85 14 [1,10,6,0,8,13,2,0,5,4,3] [] [] t189560 = true := by
  dsimp only [t189560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202850_ok,t202851_ok,t202852_ok]
  decide +kernel
def t189559 : CertTree := (.branch false t202847 [(5,t202848),(7,t202849)])
theorem t189559_ok : checkTreeNode 12 85 14 [1,10,6,13,8,0,2,0,5,4,3] [] [] t189559 = true := by
  dsimp only [t189559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202847_ok,t202848_ok,t202849_ok]
  decide +kernel
def t189558 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t189558_ok : checkTreeNode 12 85 14 [1,10,6,0,8,0,2,0,5,4,3] [13] [] t189558 = true := by
  decide +kernel
def t189557 : CertTree := (.branch false t202844 [(5,t202845),(7,t202846)])
theorem t189557_ok : checkTreeNode 12 85 14 [1,8,12,11,5,0,2,0,6,4,3] [] [] t189557 = true := by
  dsimp only [t189557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202844_ok,t202845_ok,t202846_ok]
  decide +kernel
def t189556 : CertTree := (.branch false t202841 [(5,t202842),(7,t202843)])
theorem t189556_ok : checkTreeNode 12 85 14 [1,8,11,12,5,0,2,0,6,4,3] [] [] t189556 = true := by
  dsimp only [t189556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202841_ok,t202842_ok,t202843_ok]
  decide +kernel
def t189555 : CertTree := (.conflictDup 6 8 8 11)
theorem t189555_ok : checkTreeNode 12 85 14 [1,9,0,6,5,0,2,13,8,4,3] [] [] t189555 = true := by
  decide +kernel
def t189554 : CertTree := (.conflictDup 5 7 8 11)
theorem t189554_ok : checkTreeNode 12 85 14 [1,9,0,6,5,13,2,0,8,4,3] [] [] t189554 = true := by
  decide +kernel
def t189553 : CertTree := (.branch false t202838 [(5,t202839),(7,t202840)])
theorem t189553_ok : checkTreeNode 12 85 14 [1,9,13,6,5,0,2,0,8,4,3] [] [] t189553 = true := by
  dsimp only [t189553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202838_ok,t202839_ok,t202840_ok]
  decide +kernel
def t189552 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t189552_ok : checkTreeNode 12 85 14 [1,9,0,6,5,0,2,0,8,4,3] [13] [] t189552 = true := by
  decide +kernel
def t189551 : CertTree := (.conflictDup 0 4 7 10)
theorem t189551_ok : checkTreeNode 12 85 14 [1,8,12,6,5,0,2,13,10,4,3] [] [] t189551 = true := by
  decide +kernel
def t189550 : CertTree := (.conflictDup 1 3 4 7)
theorem t189550_ok : checkTreeNode 12 85 14 [1,8,12,6,5,13,2,0,10,4,3] [] [] t189550 = true := by
  decide +kernel
def t189549 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t189549_ok : checkTreeNode 12 85 14 [1,8,12,6,5,0,2,0,10,4,3] [13] [] t189549 = true := by
  decide +kernel
def t189548 : CertTree := (.conflictDup 4 7 8 10)
theorem t189548_ok : checkTreeNode 12 85 14 [1,8,0,6,5,10,2,0,13,4,3] [] [] t189548 = true := by
  decide +kernel
def t189547 : CertTree := (.conflictDup 4 6 6 8)
theorem t189547_ok : checkTreeNode 12 85 14 [1,8,0,6,5,10,2,13,0,4,3] [] [] t189547 = true := by
  decide +kernel
def t189546 : CertTree := (.conflictDup 1 3 3 6)
theorem t189546_ok : checkTreeNode 12 85 14 [1,8,13,6,5,10,2,0,0,4,3] [] [] t189546 = true := by
  decide +kernel
def t189545 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t189545_ok : checkTreeNode 12 85 14 [1,8,0,6,5,10,2,0,0,4,3] [13] [] t189545 = true := by
  decide +kernel
def t163176 : CertTree := (.branch false t189563 [(3,t189564),(5,t189565),(7,t189566)])
theorem t163176_ok : checkTreeNode 12 85 13 [1,10,8,0,6,0,2,0,5,4,3] [] [] t163176 = true := by
  dsimp only [t163176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189563_ok,t189564_ok,t189565_ok,t189566_ok]
  decide +kernel
def t163175 : CertTree := (.advance 5 7 t189562)
theorem t163175_ok : checkTreeNode 12 85 13 [1,0,6,10,8,11,2,0,5,4,3] [] [] t163175 = true := by
  dsimp only [t163175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189562_ok]
  decide +kernel
def t163174 : CertTree := (.branch false t189558 [(3,t189559),(5,t189560),(7,t189561)])
theorem t163174_ok : checkTreeNode 12 85 13 [1,10,6,0,8,0,2,0,5,4,3] [] [] t163174 = true := by
  dsimp only [t163174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189558_ok,t189559_ok,t189560_ok,t189561_ok]
  decide +kernel
def t163173 : CertTree := (.dual 10003 [(476,p 0x4c831439882c418820c2),(953,p 0x44731431882c418820c2)] [])
theorem t163173_ok : checkTreeNode 12 85 13 [1,8,0,11,5,0,2,12,6,4,3] [] [] t163173 = true := by
  decide +kernel
def t163172 : CertTree := (.dual 2 [(1,p 0x44841c18c6),(1,p 0x18c6)] [])
theorem t163172_ok : checkTreeNode 12 85 13 [1,8,0,11,5,12,2,0,6,4,3] [] [] t163172 = true := by
  decide +kernel
def t163171 : CertTree := (.advance 8 11 t189557)
theorem t163171_ok : checkTreeNode 12 85 13 [1,8,12,11,5,0,2,0,6,4,3] [] [] t163171 = true := by
  dsimp only [t163171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189557_ok]
  decide +kernel
def t163170 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t163170_ok : checkTreeNode 12 85 13 [1,8,0,11,5,0,2,0,6,4,3] [12] [] t163170 = true := by
  decide +kernel
def t163169 : CertTree := (.conflictDup 0 3 6 9)
theorem t163169_ok : checkTreeNode 12 85 13 [1,8,11,0,5,0,2,12,6,4,3] [] [] t163169 = true := by
  decide +kernel
def t163168 : CertTree := (.conflictDup 1 3 4 7)
theorem t163168_ok : checkTreeNode 12 85 13 [1,8,11,0,5,12,2,0,6,4,3] [] [] t163168 = true := by
  decide +kernel
def t163167 : CertTree := (.advance 8 11 t189556)
theorem t163167_ok : checkTreeNode 12 85 13 [1,8,11,12,5,0,2,0,6,4,3] [] [] t163167 = true := by
  dsimp only [t163167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189556_ok]
  decide +kernel
def t163166 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t163166_ok : checkTreeNode 12 85 13 [1,8,11,0,5,0,2,0,6,4,3] [12] [] t163166 = true := by
  decide +kernel
def t163165 : CertTree := (.branch false t189552 [(2,t189553),(5,t189554),(7,t189555)])
theorem t163165_ok : checkTreeNode 12 85 13 [1,9,0,6,5,0,2,0,8,4,3] [] [] t163165 = true := by
  dsimp only [t163165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189552_ok,t189553_ok,t189554_ok,t189555_ok]
  decide +kernel
def t163164 : CertTree := (.conflictDup 6 8 8 10)
theorem t163164_ok : checkTreeNode 12 85 13 [1,8,0,6,5,0,2,12,10,4,3] [] [] t163164 = true := by
  decide +kernel
def t163163 : CertTree := (.conflictDup 4 6 8 11)
theorem t163163_ok : checkTreeNode 12 85 13 [1,8,0,6,5,12,2,0,10,4,3] [] [] t163163 = true := by
  decide +kernel
def t163162 : CertTree := (.branch false t189549 [(5,t189550),(7,t189551)])
theorem t163162_ok : checkTreeNode 12 85 13 [1,8,12,6,5,0,2,0,10,4,3] [] [] t163162 = true := by
  dsimp only [t163162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189549_ok,t189550_ok,t189551_ok]
  decide +kernel
def t163161 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t163161_ok : checkTreeNode 12 85 13 [1,8,0,6,5,0,2,0,10,4,3] [12] [] t163161 = true := by
  decide +kernel
def t163160 : CertTree := (.branch false t189545 [(2,t189546),(7,t189547),(8,t189548)])
theorem t163160_ok : checkTreeNode 12 85 13 [1,8,0,6,5,10,2,0,0,4,3] [] [] t163160 = true := by
  dsimp only [t163160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189545_ok,t189546_ok,t189547_ok,t189548_ok]
  decide +kernel
def t125255 : CertTree := (.conflictDup 2 4 6 9)
theorem t125255_ok : checkTreeNode 12 85 12 [1,0,10,8,6,0,2,11,5,4,3] [] [] t125255 = true := by
  decide +kernel
def t125254 : CertTree := (.dual 9998 [(833,p 0x5cb41c520c2105162882),(1667,p 0xa1082)] [])
theorem t125254_ok : checkTreeNode 12 85 12 [1,0,10,8,6,11,2,0,5,4,3] [] [] t125254 = true := by
  decide +kernel
def t125253 : CertTree := (.conflictDup 0 2 8 11)
theorem t125253_ok : checkTreeNode 12 85 12 [1,11,10,8,6,0,2,0,5,4,3] [] [] t125253 = true := by
  decide +kernel
def t125252 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t125252_ok : checkTreeNode 12 85 12 [1,0,10,8,6,0,2,0,5,4,3] [11] [] t125252 = true := by
  decide +kernel
def t125251 : CertTree := (.conflictDup 3 5 7 9)
theorem t125251_ok : checkTreeNode 12 85 12 [1,0,8,10,6,0,2,11,5,4,3] [] [] t125251 = true := by
  decide +kernel
def t125250 : CertTree := (.dual 9998 [(833,p 0x5cb41c520c2105162882),(1667,p 0xa1082)] [])
theorem t125250_ok : checkTreeNode 12 85 12 [1,0,8,10,6,11,2,0,5,4,3] [] [] t125250 = true := by
  decide +kernel
def t125249 : CertTree := (.conflictDup 0 2 8 11)
theorem t125249_ok : checkTreeNode 12 85 12 [1,11,8,10,6,0,2,0,5,4,3] [] [] t125249 = true := by
  decide +kernel
def t125248 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t125248_ok : checkTreeNode 12 85 12 [1,0,8,10,6,0,2,0,5,4,3] [11] [] t125248 = true := by
  decide +kernel
def t125247 : CertTree := (.advance 8 11 t163176)
theorem t125247_ok : checkTreeNode 12 85 12 [1,10,8,0,6,0,2,0,5,4,3] [] [] t125247 = true := by
  dsimp only [t125247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163176_ok]
  decide +kernel
def t125246 : CertTree := (.conflictDup 2 4 7 9)
theorem t125246_ok : checkTreeNode 12 85 12 [1,0,6,10,8,0,2,11,5,4,3] [] [] t125246 = true := by
  decide +kernel
def t125245 : CertTree := (.advance 8 11 t163175)
theorem t125245_ok : checkTreeNode 12 85 12 [1,0,6,10,8,11,2,0,5,4,3] [] [] t125245 = true := by
  dsimp only [t125245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163175_ok]
  decide +kernel
def t125244 : CertTree := (.conflictDup 0 2 8 11)
theorem t125244_ok : checkTreeNode 12 85 12 [1,11,6,10,8,0,2,0,5,4,3] [] [] t125244 = true := by
  decide +kernel
def t125243 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t125243_ok : checkTreeNode 12 85 12 [1,0,6,10,8,0,2,0,5,4,3] [11] [] t125243 = true := by
  decide +kernel
def t125242 : CertTree := (.advance 8 11 t163174)
theorem t125242_ok : checkTreeNode 12 85 12 [1,10,6,0,8,0,2,0,5,4,3] [] [] t125242 = true := by
  dsimp only [t125242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163174_ok]
  decide +kernel
def t125241 : CertTree := (.conflictDup 3 5 6 9)
theorem t125241_ok : checkTreeNode 12 85 12 [1,0,6,8,10,0,2,11,5,4,3] [] [] t125241 = true := by
  decide +kernel
def t125240 : CertTree := (.dual 9998 [(833,p 0x5cb41c520c2105162882),(1667,p 0xa1082)] [])
theorem t125240_ok : checkTreeNode 12 85 12 [1,0,6,8,10,11,2,0,5,4,3] [] [] t125240 = true := by
  decide +kernel
def t125239 : CertTree := (.conflictDup 0 2 8 11)
theorem t125239_ok : checkTreeNode 12 85 12 [1,11,6,8,10,0,2,0,5,4,3] [] [] t125239 = true := by
  decide +kernel
def t125238 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t125238_ok : checkTreeNode 12 85 12 [1,0,6,8,10,0,2,0,5,4,3] [11] [] t125238 = true := by
  decide +kernel
def t125237 : CertTree := (.conflictDup 6 8 8 11)
theorem t125237_ok : checkTreeNode 12 85 12 [1,8,0,0,5,0,2,11,6,4,3] [] [] t125237 = true := by
  decide +kernel
def t125236 : CertTree := (.conflictDup 5 7 8 11)
theorem t125236_ok : checkTreeNode 12 85 12 [1,8,0,0,5,11,2,0,6,4,3] [] [] t125236 = true := by
  decide +kernel
def t125235 : CertTree := (.branch false t163170 [(2,t163171),(5,t163172),(7,t163173)])
theorem t125235_ok : checkTreeNode 12 85 12 [1,8,0,11,5,0,2,0,6,4,3] [] [] t125235 = true := by
  dsimp only [t125235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163170_ok,t163171_ok,t163172_ok,t163173_ok]
  decide +kernel
def t125234 : CertTree := (.branch false t163166 [(3,t163167),(5,t163168),(7,t163169)])
theorem t125234_ok : checkTreeNode 12 85 12 [1,8,11,0,5,0,2,0,6,4,3] [] [] t125234 = true := by
  dsimp only [t125234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163166_ok,t163167_ok,t163168_ok,t163169_ok]
  decide +kernel
def t125233 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t125233_ok : checkTreeNode 12 85 12 [1,8,0,0,5,0,2,0,6,4,3] [11] [] t125233 = true := by
  decide +kernel
def t125232 : CertTree := (.advance 8 10 t163165)
theorem t125232_ok : checkTreeNode 12 85 12 [1,9,0,6,5,0,2,0,8,4,3] [] [] t125232 = true := by
  dsimp only [t125232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163165_ok]
  decide +kernel
def t125231 : CertTree := (.branch false t163161 [(2,t163162),(5,t163163),(7,t163164)])
theorem t125231_ok : checkTreeNode 12 85 12 [1,8,0,6,5,0,2,0,10,4,3] [] [] t125231 = true := by
  dsimp only [t125231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163161_ok,t163162_ok,t163163_ok,t163164_ok]
  decide +kernel
def t125230 : CertTree := (.advance 5 7 t163160)
theorem t125230_ok : checkTreeNode 12 85 12 [1,8,0,6,5,10,2,0,0,4,3] [] [] t125230 = true := by
  dsimp only [t125230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163160_ok]
  decide +kernel
def t125229 : CertTree := (.conflictDup 0 3 8 10)
theorem t125229_ok : checkTreeNode 12 85 12 [1,8,6,0,5,0,2,10,11,4,3] [] [] t125229 = true := by
  decide +kernel
def t125228 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t125228_ok : checkTreeNode 12 85 12 [1,8,6,0,5,11,2,10,0,4,3] [] [] t125228 = true := by
  decide +kernel
def t125227 : CertTree := (.dual 10000 [(556,p 0xb96940b49c89062873103986),(555,p 0x5cb4a05a4e4483143988)] [])
theorem t125227_ok : checkTreeNode 12 85 12 [1,8,6,11,5,0,2,10,0,4,3] [] [] t125227 = true := by
  decide +kernel
def t125226 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t125226_ok : checkTreeNode 12 85 12 [1,8,6,0,5,0,2,10,0,4,3] [11] [] t125226 = true := by
  decide +kernel
def t88341 : CertTree := (.conflictDup 6 8 8 11)
theorem t88341_ok : checkTreeNode 12 85 11 [1,0,0,8,6,0,2,10,5,4,3] [] [] t88341 = true := by
  decide +kernel
def t88340 : CertTree := (.conflictDup 5 7 8 11)
theorem t88340_ok : checkTreeNode 12 85 11 [1,0,0,8,6,10,2,0,5,4,3] [] [] t88340 = true := by
  decide +kernel
def t88339 : CertTree := (.branch false t125252 [(1,t125253),(5,t125254),(7,t125255)])
theorem t88339_ok : checkTreeNode 12 85 11 [1,0,10,8,6,0,2,0,5,4,3] [] [] t88339 = true := by
  dsimp only [t88339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125252_ok,t125253_ok,t125254_ok,t125255_ok]
  decide +kernel
def t88338 : CertTree := (.dual 9 [(1,p 0x2e5a0e44731439882c418820c2),(2,p 0x631818c6)] [])
theorem t88338_ok : checkTreeNode 12 85 11 [1,10,0,8,6,0,2,0,5,4,3] [] [] t88338 = true := by
  decide +kernel
def t88337 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t88337_ok : checkTreeNode 12 85 11 [1,0,0,8,6,0,2,0,5,4,3] [10] [] t88337 = true := by
  decide +kernel
def t88336 : CertTree := (.conflictDup 6 8 8 11)
theorem t88336_ok : checkTreeNode 12 85 11 [1,0,8,0,6,0,2,10,5,4,3] [] [] t88336 = true := by
  decide +kernel
def t88335 : CertTree := (.conflictDup 5 7 8 11)
theorem t88335_ok : checkTreeNode 12 85 11 [1,0,8,0,6,10,2,0,5,4,3] [] [] t88335 = true := by
  decide +kernel
def t88334 : CertTree := (.branch false t125248 [(1,t125249),(5,t125250),(7,t125251)])
theorem t88334_ok : checkTreeNode 12 85 11 [1,0,8,10,6,0,2,0,5,4,3] [] [] t88334 = true := by
  dsimp only [t88334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125248_ok,t125249_ok,t125250_ok,t125251_ok]
  decide +kernel
def t88333 : CertTree := (.advance 0 2 t125247)
theorem t88333_ok : checkTreeNode 12 85 11 [1,10,8,0,6,0,2,0,5,4,3] [] [] t88333 = true := by
  dsimp only [t88333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125247_ok]
  decide +kernel
def t88332 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t88332_ok : checkTreeNode 12 85 11 [1,0,8,0,6,0,2,0,5,4,3] [10] [] t88332 = true := by
  decide +kernel
def t88331 : CertTree := (.conflictDup 6 8 8 11)
theorem t88331_ok : checkTreeNode 12 85 11 [1,0,6,0,8,0,2,10,5,4,3] [] [] t88331 = true := by
  decide +kernel
def t88330 : CertTree := (.conflictDup 5 7 8 11)
theorem t88330_ok : checkTreeNode 12 85 11 [1,0,6,0,8,10,2,0,5,4,3] [] [] t88330 = true := by
  decide +kernel
def t88329 : CertTree := (.branch false t125243 [(1,t125244),(5,t125245),(7,t125246)])
theorem t88329_ok : checkTreeNode 12 85 11 [1,0,6,10,8,0,2,0,5,4,3] [] [] t88329 = true := by
  dsimp only [t88329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125243_ok,t125244_ok,t125245_ok,t125246_ok]
  decide +kernel
def t88328 : CertTree := (.advance 0 2 t125242)
theorem t88328_ok : checkTreeNode 12 85 11 [1,10,6,0,8,0,2,0,5,4,3] [] [] t88328 = true := by
  dsimp only [t88328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125242_ok]
  decide +kernel
def t88327 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t88327_ok : checkTreeNode 12 85 11 [1,0,6,0,8,0,2,0,5,4,3] [10] [] t88327 = true := by
  decide +kernel
def t88326 : CertTree := (.conflictDup 6 8 8 11)
theorem t88326_ok : checkTreeNode 12 85 11 [1,0,6,8,0,0,2,10,5,4,3] [] [] t88326 = true := by
  decide +kernel
def t88325 : CertTree := (.conflictDup 5 7 8 11)
theorem t88325_ok : checkTreeNode 12 85 11 [1,0,6,8,0,10,2,0,5,4,3] [] [] t88325 = true := by
  decide +kernel
def t88324 : CertTree := (.branch false t125238 [(1,t125239),(5,t125240),(7,t125241)])
theorem t88324_ok : checkTreeNode 12 85 11 [1,0,6,8,10,0,2,0,5,4,3] [] [] t88324 = true := by
  dsimp only [t88324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125238_ok,t125239_ok,t125240_ok,t125241_ok]
  decide +kernel
def t88323 : CertTree := (.dual 8 [(1,p 0x4c941c79a2948),(1,p 0x44841c79a2948),(1,p 0x44841c7962948)] [])
theorem t88323_ok : checkTreeNode 12 85 11 [1,10,6,8,0,0,2,0,5,4,3] [] [] t88323 = true := by
  decide +kernel
def t88322 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t88322_ok : checkTreeNode 12 85 11 [1,0,6,8,0,0,2,0,5,4,3] [10] [] t88322 = true := by
  decide +kernel
def t88321 : CertTree := (.branch false t125233 [(2,t125234),(3,t125235),(5,t125236),(7,t125237)])
theorem t88321_ok : checkTreeNode 12 85 11 [1,8,0,0,5,0,2,0,6,4,3] [] [] t88321 = true := by
  dsimp only [t88321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125233_ok,t125234_ok,t125235_ok,t125236_ok,t125237_ok]
  decide +kernel
def t88320 : CertTree := (.advance 3 5 t125232)
theorem t88320_ok : checkTreeNode 12 85 11 [1,9,0,6,5,0,2,0,8,4,3] [] [] t88320 = true := by
  dsimp only [t88320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125232_ok]
  decide +kernel
def t88319 : CertTree := (.advance 3 5 t125231)
theorem t88319_ok : checkTreeNode 12 85 11 [1,8,0,6,5,0,2,0,10,4,3] [] [] t88319 = true := by
  dsimp only [t88319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125231_ok]
  decide +kernel
def t88318 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c8314418834518828c2),(1,p 0x5cb4a05a4e4c831439882c518828c2)] [])
theorem t88318_ok : checkTreeNode 12 85 11 [1,8,0,6,5,0,2,10,0,4,3] [] [] t88318 = true := by
  decide +kernel
def t88317 : CertTree := (.advance 3 5 t125230)
theorem t88317_ok : checkTreeNode 12 85 11 [1,8,0,6,5,10,2,0,0,4,3] [] [] t88317 = true := by
  dsimp only [t88317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125230_ok]
  decide +kernel
def t88316 : CertTree := (.dual 10003 [(714,p 0xbae520e4473143988),(715,p 0xbaa4a0e4473143988)] [])
theorem t88316_ok : checkTreeNode 12 85 11 [1,8,10,6,5,0,2,0,0,4,3] [] [] t88316 = true := by
  decide +kernel
def t88315 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t88315_ok : checkTreeNode 12 85 11 [1,8,0,6,5,0,2,0,0,4,3] [10] [] t88315 = true := by
  decide +kernel
def t88314 : CertTree := (.conflictDup 1 3 8 10)
theorem t88314_ok : checkTreeNode 12 85 11 [1,8,6,0,5,0,2,0,10,4,3] [] [] t88314 = true := by
  decide +kernel
def t88313 : CertTree := (.branch false t125226 [(3,t125227),(5,t125228),(8,t125229)])
theorem t88313_ok : checkTreeNode 12 85 11 [1,8,6,0,5,0,2,10,0,4,3] [] [] t88313 = true := by
  dsimp only [t88313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125226_ok,t125227_ok,t125228_ok,t125229_ok]
  decide +kernel
def t88312 : CertTree := (.conflictDup 0 3 4 6)
theorem t88312_ok : checkTreeNode 12 85 11 [1,8,6,0,5,10,2,0,0,4,3] [] [] t88312 = true := by
  decide +kernel
def t88311 : CertTree := (.conflictDup 0 3 3 5)
theorem t88311_ok : checkTreeNode 12 85 11 [1,8,6,10,5,0,2,0,0,4,3] [] [] t88311 = true := by
  decide +kernel
def t88310 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t88310_ok : checkTreeNode 12 85 11 [1,8,6,0,5,0,2,0,0,4,3] [10] [] t88310 = true := by
  decide +kernel
def t52427 : CertTree := (.branch false t88337 [(1,t88338),(2,t88339),(5,t88340),(7,t88341)])
theorem t52427_ok : checkTreeNode 12 85 10 [1,0,0,8,6,0,2,0,5,4,3] [] [] t52427 = true := by
  dsimp only [t52427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88337_ok,t88338_ok,t88339_ok,t88340_ok,t88341_ok]
  decide +kernel
def t52426 : CertTree := (.branch false t88332 [(1,t88333),(3,t88334),(5,t88335),(7,t88336)])
theorem t52426_ok : checkTreeNode 12 85 10 [1,0,8,0,6,0,2,0,5,4,3] [] [] t52426 = true := by
  dsimp only [t52426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88332_ok,t88333_ok,t88334_ok,t88335_ok,t88336_ok]
  decide +kernel
def t52425 : CertTree := (.branch false t88327 [(1,t88328),(3,t88329),(5,t88330),(7,t88331)])
theorem t52425_ok : checkTreeNode 12 85 10 [1,0,6,0,8,0,2,0,5,4,3] [] [] t52425 = true := by
  dsimp only [t52425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88327_ok,t88328_ok,t88329_ok,t88330_ok,t88331_ok]
  decide +kernel
def t52424 : CertTree := (.branch false t88322 [(1,t88323),(4,t88324),(5,t88325),(7,t88326)])
theorem t52424_ok : checkTreeNode 12 85 10 [1,0,6,8,0,0,2,0,5,4,3] [] [] t52424 = true := by
  dsimp only [t52424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88322_ok,t88323_ok,t88324_ok,t88325_ok,t88326_ok]
  decide +kernel
def t52423 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t52423_ok : checkTreeNode 12 85 10 [1,0,8,0,5,0,2,9,6,4,3] [] [] t52423 = true := by
  decide +kernel
def t52422 : CertTree := (.dual 10003 [(417,p 0x2e5a0e2d0612828f1c83162882),(833,p 0x990838b10830e1882),(833,p 0x890838b10830e1882)] [])
theorem t52422_ok : checkTreeNode 12 85 10 [1,0,8,0,5,9,2,0,6,4,3] [] [] t52422 = true := by
  decide +kernel
def t52421 : CertTree := (.dual 20 [(2,p 0x2e5a0e447314398818c3162882),(1,p 0x890838f1cc50e1882)] [])
theorem t52421_ok : checkTreeNode 12 85 10 [1,0,8,9,5,0,2,0,6,4,3] [] [] t52421 = true := by
  decide +kernel
def t52420 : CertTree := (.conflictDup 0 2 8 10)
theorem t52420_ok : checkTreeNode 12 85 10 [1,9,8,0,5,0,2,0,6,4,3] [] [] t52420 = true := by
  decide +kernel
def t52419 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t52419_ok : checkTreeNode 12 85 10 [1,0,8,0,5,0,2,0,6,4,3] [9] [] t52419 = true := by
  decide +kernel
def t52418 : CertTree := (.advance 8 10 t88321)
theorem t52418_ok : checkTreeNode 12 85 10 [1,8,0,0,5,0,2,0,6,4,3] [] [] t52418 = true := by
  dsimp only [t52418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88321_ok]
  decide +kernel
def t52417 : CertTree := (.conflictDup 3 5 6 8)
theorem t52417_ok : checkTreeNode 12 85 10 [1,0,0,6,5,0,2,9,8,4,3] [] [] t52417 = true := by
  decide +kernel
def t52416 : CertTree := (.conflictDup 3 5 5 7)
theorem t52416_ok : checkTreeNode 12 85 10 [1,0,0,6,5,9,2,0,8,4,3] [] [] t52416 = true := by
  decide +kernel
def t52415 : CertTree := (.conflictDup 2 4 8 11)
theorem t52415_ok : checkTreeNode 12 85 10 [1,0,9,6,5,0,2,0,8,4,3] [] [] t52415 = true := by
  decide +kernel
def t52414 : CertTree := (.advance 0 2 t88320)
theorem t52414_ok : checkTreeNode 12 85 10 [1,9,0,6,5,0,2,0,8,4,3] [] [] t52414 = true := by
  dsimp only [t52414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88320_ok]
  decide +kernel
def t52413 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t52413_ok : checkTreeNode 12 85 10 [1,0,0,6,5,0,2,0,8,4,3] [9] [] t52413 = true := by
  decide +kernel
def t52412 : CertTree := (.branch false t88315 [(2,t88316),(5,t88317),(7,t88318),(8,t88319)])
theorem t52412_ok : checkTreeNode 12 85 10 [1,8,0,6,5,0,2,0,0,4,3] [] [] t52412 = true := by
  dsimp only [t52412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88315_ok,t88316_ok,t88317_ok,t88318_ok,t88319_ok]
  decide +kernel
def t52411 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t52411_ok : checkTreeNode 12 85 10 [1,0,6,0,5,0,2,9,8,4,3] [] [] t52411 = true := by
  decide +kernel
def t52410 : CertTree := (.dual 10003 [(417,p 0x2e5a0e2d0612828f1c83162882),(833,p 0x990838b10830e1882),(833,p 0x890838b10830e1882)] [])
theorem t52410_ok : checkTreeNode 12 85 10 [1,0,6,0,5,9,2,0,8,4,3] [] [] t52410 = true := by
  decide +kernel
def t52409 : CertTree := (.conflictDup 2 4 8 11)
theorem t52409_ok : checkTreeNode 12 85 10 [1,0,6,9,5,0,2,0,8,4,3] [] [] t52409 = true := by
  decide +kernel
def t52408 : CertTree := (.conflictDup 1 3 8 11)
theorem t52408_ok : checkTreeNode 12 85 10 [1,9,6,0,5,0,2,0,8,4,3] [] [] t52408 = true := by
  decide +kernel
def t52407 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t52407_ok : checkTreeNode 12 85 10 [1,0,6,0,5,0,2,0,8,4,3] [9] [] t52407 = true := by
  decide +kernel
def t52406 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t52406_ok : checkTreeNode 12 85 10 [1,0,6,0,5,0,2,8,9,4,3] [] [] t52406 = true := by
  decide +kernel
def t52405 : CertTree := (.dual 10002 [(417,p 0x2e5a502d2716930f1c83162882),(1666,p 0x16948b10830e1882)] [])
theorem t52405_ok : checkTreeNode 12 85 10 [1,0,6,0,5,9,2,8,0,4,3] [] [] t52405 = true := by
  decide +kernel
def t52404 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398818c3162882)] [])
theorem t52404_ok : checkTreeNode 12 85 10 [1,0,6,9,5,0,2,8,0,4,3] [] [] t52404 = true := by
  decide +kernel
def t52403 : CertTree := (.conflictDup 0 2 6 8)
theorem t52403_ok : checkTreeNode 12 85 10 [1,9,6,0,5,0,2,8,0,4,3] [] [] t52403 = true := by
  decide +kernel
def t52402 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t52402_ok : checkTreeNode 12 85 10 [1,0,6,0,5,0,2,8,0,4,3] [9] [] t52402 = true := by
  decide +kernel
def t52401 : CertTree := (.branch false t88310 [(3,t88311),(5,t88312),(7,t88313),(8,t88314)])
theorem t52401_ok : checkTreeNode 12 85 10 [1,8,6,0,5,0,2,0,0,4,3] [] [] t52401 = true := by
  dsimp only [t52401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88310_ok,t88311_ok,t88312_ok,t88313_ok,t88314_ok]
  decide +kernel
def t27611 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t27611_ok : checkTreeNode 12 85 9 [1,0,0,0,6,0,2,8,5,4,3] [] [] t27611 = true := by
  decide +kernel
def t27610 : CertTree := (.dual 10000 [(476,p 0x5cb41c5a0c29052279a3082),(1191,p 0x1121071638e1882),(238,p 0x1638a1082)] [])
theorem t27610_ok : checkTreeNode 12 85 9 [1,0,0,0,6,8,2,0,5,4,3] [] [] t27610 = true := by
  decide +kernel
def t27609 : CertTree := (.advance 8 10 t52427)
theorem t27609_ok : checkTreeNode 12 85 9 [1,0,0,8,6,0,2,0,5,4,3] [] [] t27609 = true := by
  dsimp only [t27609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52427_ok]
  decide +kernel
def t27608 : CertTree := (.advance 8 10 t52426)
theorem t27608_ok : checkTreeNode 12 85 9 [1,0,8,0,6,0,2,0,5,4,3] [] [] t27608 = true := by
  dsimp only [t27608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52426_ok]
  decide +kernel
def t27607 : CertTree := (.conflictDup 0 2 8 10)
theorem t27607_ok : checkTreeNode 12 85 9 [1,8,0,0,6,0,2,0,5,4,3] [] [] t27607 = true := by
  decide +kernel
def t27606 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t27606_ok : checkTreeNode 12 85 9 [1,0,0,0,6,0,2,0,5,4,3] [8] [] t27606 = true := by
  decide +kernel
def t27605 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t27605_ok : checkTreeNode 12 85 9 [1,0,6,0,0,0,2,8,5,4,3] [] [] t27605 = true := by
  decide +kernel
def t27604 : CertTree := (.dual 10000 [(278,p 0x5cb41c5a0c4cf1c83162882),(555,p 0x5cb41c520c3cf1483122082),(2223,p 0xb10840a1082),(277,p 0x294a)] [])
theorem t27604_ok : checkTreeNode 12 85 9 [1,0,6,0,0,8,2,0,5,4,3] [] [] t27604 = true := by
  decide +kernel
def t27603 : CertTree := (.advance 8 10 t52425)
theorem t27603_ok : checkTreeNode 12 85 9 [1,0,6,0,8,0,2,0,5,4,3] [] [] t27603 = true := by
  dsimp only [t27603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52425_ok]
  decide +kernel
def t27602 : CertTree := (.advance 8 10 t52424)
theorem t27602_ok : checkTreeNode 12 85 9 [1,0,6,8,0,0,2,0,5,4,3] [] [] t27602 = true := by
  dsimp only [t27602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52424_ok]
  decide +kernel
def t27601 : CertTree := (.conflictDup 0 2 8 10)
theorem t27601_ok : checkTreeNode 12 85 9 [1,8,6,0,0,0,2,0,5,4,3] [] [] t27601 = true := by
  decide +kernel
def t27600 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t27600_ok : checkTreeNode 12 85 9 [1,0,6,0,0,0,2,0,5,4,3] [8] [] t27600 = true := by
  decide +kernel
def t27599 : CertTree := (.conflictDup 6 8 8 10)
theorem t27599_ok : checkTreeNode 12 85 9 [1,0,0,0,5,0,2,8,6,4,3] [] [] t27599 = true := by
  decide +kernel
def t27598 : CertTree := (.conflictDup 4 6 8 11)
theorem t27598_ok : checkTreeNode 12 85 9 [1,0,0,0,5,8,2,0,6,4,3] [] [] t27598 = true := by
  decide +kernel
def t27597 : CertTree := (.conflictDup 3 5 8 11)
theorem t27597_ok : checkTreeNode 12 85 9 [1,0,0,8,5,0,2,0,6,4,3] [] [] t27597 = true := by
  decide +kernel
def t27596 : CertTree := (.branch false t52419 [(1,t52420),(3,t52421),(5,t52422),(7,t52423)])
theorem t27596_ok : checkTreeNode 12 85 9 [1,0,8,0,5,0,2,0,6,4,3] [] [] t27596 = true := by
  dsimp only [t27596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52419_ok,t52420_ok,t52421_ok,t52422_ok,t52423_ok]
  decide +kernel
def t27595 : CertTree := (.advance 0 2 t52418)
theorem t27595_ok : checkTreeNode 12 85 9 [1,8,0,0,5,0,2,0,6,4,3] [] [] t27595 = true := by
  dsimp only [t27595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52418_ok]
  decide +kernel
def t27594 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t27594_ok : checkTreeNode 12 85 9 [1,0,0,0,5,0,2,0,6,4,3] [8] [] t27594 = true := by
  decide +kernel
def t27593 : CertTree := (.branch false t52413 [(1,t52414),(2,t52415),(5,t52416),(7,t52417)])
theorem t27593_ok : checkTreeNode 12 85 9 [1,0,0,6,5,0,2,0,8,4,3] [] [] t27593 = true := by
  dsimp only [t27593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52413_ok,t52414_ok,t52415_ok,t52416_ok,t52417_ok]
  decide +kernel
def t27592 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t27592_ok : checkTreeNode 12 85 9 [1,0,0,6,5,0,2,8,0,4,3] [] [] t27592 = true := by
  decide +kernel
def t27591 : CertTree := (.dual 9999 [(588,p 0xbae5a0e290610828841079e3882),(1177,p 0x1744841c38a1082),(294,p 0xa1082)] [])
theorem t27591_ok : checkTreeNode 12 85 9 [1,0,0,6,5,8,2,0,0,4,3] [] [] t27591 = true := by
  decide +kernel
def t27590 : CertTree := (.dual 10000 [(833,p 0xbae5a0e448314398818c3162882),(834,p 0x2e890838f18c50e1882)] [])
theorem t27590_ok : checkTreeNode 12 85 9 [1,0,8,6,5,0,2,0,0,4,3] [] [] t27590 = true := by
  decide +kernel
def t27589 : CertTree := (.advance 0 2 t52412)
theorem t27589_ok : checkTreeNode 12 85 9 [1,8,0,6,5,0,2,0,0,4,3] [] [] t27589 = true := by
  dsimp only [t27589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52412_ok]
  decide +kernel
def t27588 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t27588_ok : checkTreeNode 12 85 9 [1,0,0,6,5,0,2,0,0,4,3] [8] [] t27588 = true := by
  decide +kernel
def t27587 : CertTree := (.branch false t52407 [(1,t52408),(3,t52409),(5,t52410),(7,t52411)])
theorem t27587_ok : checkTreeNode 12 85 9 [1,0,6,0,5,0,2,0,8,4,3] [] [] t27587 = true := by
  dsimp only [t27587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52407_ok,t52408_ok,t52409_ok,t52410_ok,t52411_ok]
  decide +kernel
def t27586 : CertTree := (.branch false t52402 [(1,t52403),(3,t52404),(5,t52405),(8,t52406)])
theorem t27586_ok : checkTreeNode 12 85 9 [1,0,6,0,5,0,2,8,0,4,3] [] [] t27586 = true := by
  dsimp only [t27586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52402_ok,t52403_ok,t52404_ok,t52405_ok,t52406_ok]
  decide +kernel
def t27585 : CertTree := (.dual 10000 [(93,p 0xbae5a0e2d0616829120831e3882),(277,p 0xbae5a0e2d0612828f1c83162882),(1111,p 0x5d1210710830b10830e1882),(556,p 0x2e890838b10830e1882)] [])
theorem t27585_ok : checkTreeNode 12 85 9 [1,0,6,0,5,8,2,0,0,4,3] [] [] t27585 = true := by
  decide +kernel
def t27584 : CertTree := (.dual 10000 [(833,p 0xbae5a0e448314398818c3162882),(834,p 0x2e890838f18c50e1882)] [])
theorem t27584_ok : checkTreeNode 12 85 9 [1,0,6,8,5,0,2,0,0,4,3] [] [] t27584 = true := by
  decide +kernel
def t27583 : CertTree := (.advance 0 2 t52401)
theorem t27583_ok : checkTreeNode 12 85 9 [1,8,6,0,5,0,2,0,0,4,3] [] [] t27583 = true := by
  dsimp only [t27583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52401_ok]
  decide +kernel
def t27582 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t27582_ok : checkTreeNode 12 85 9 [1,0,6,0,5,0,2,0,0,4,3] [8] [] t27582 = true := by
  decide +kernel
def t13896 : CertTree := (.branch false t27606 [(1,t27607),(2,t27608),(3,t27609),(5,t27610),(7,t27611)])
theorem t13896_ok : checkTreeNode 12 85 8 [1,0,0,0,6,0,2,0,5,4,3] [] [] t13896 = true := by
  dsimp only [t13896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27606_ok,t27607_ok,t27608_ok,t27609_ok,t27610_ok,t27611_ok]
  decide +kernel
def t13895 : CertTree := (.branch false t27600 [(1,t27601),(3,t27602),(4,t27603),(5,t27604),(7,t27605)])
theorem t13895_ok : checkTreeNode 12 85 8 [1,0,6,0,0,0,2,0,5,4,3] [] [] t13895 = true := by
  dsimp only [t13895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27600_ok,t27601_ok,t27602_ok,t27603_ok,t27604_ok,t27605_ok]
  decide +kernel
def t13894 : CertTree := (.branch false t27594 [(1,t27595),(2,t27596),(3,t27597),(5,t27598),(7,t27599)])
theorem t13894_ok : checkTreeNode 12 85 8 [1,0,0,0,5,0,2,0,6,4,3] [] [] t13894 = true := by
  dsimp only [t13894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27594_ok,t27595_ok,t27596_ok,t27597_ok,t27598_ok,t27599_ok]
  decide +kernel
def t13893 : CertTree := (.branch false t27588 [(1,t27589),(2,t27590),(5,t27591),(7,t27592),(8,t27593)])
theorem t13893_ok : checkTreeNode 12 85 8 [1,0,0,6,5,0,2,0,0,4,3] [] [] t13893 = true := by
  dsimp only [t13893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27588_ok,t27589_ok,t27590_ok,t27591_ok,t27592_ok,t27593_ok]
  decide +kernel
def t13892 : CertTree := (.branch false t27582 [(1,t27583),(3,t27584),(5,t27585),(7,t27586),(8,t27587)])
theorem t13892_ok : checkTreeNode 12 85 8 [1,0,6,0,5,0,2,0,0,4,3] [] [] t13892 = true := by
  dsimp only [t13892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27582_ok,t27583_ok,t27584_ok,t27585_ok,t27586_ok,t27587_ok]
  decide +kernel
def t6299 : CertTree := (.dual 48 [(2,p 0x2689e6962882),(1,p 0x2279a5922082),(2,p 0x2279a4922082),(3,p 0x1e69638e1882),(1,p 0x34b10840a1082)] [])
theorem t6299_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,2,6,5,4,3] [] [] t6299 = true := by
  decide +kernel
def t6298 : CertTree := (.dual 10000 [(714,p 0xb96838b41879e7922082),(179,p 0xb92838941879248e1882),(1518,p 0x69238a1082),(982,p 0x1238a1082)] [])
theorem t6298_ok : checkTreeNode 12 85 7 [1,0,0,0,0,6,2,0,5,4,3] [] [] t6298 = true := by
  decide +kernel
def t6297 : CertTree := (.advance 9 11 t13896)
theorem t6297_ok : checkTreeNode 12 85 7 [1,0,0,0,6,0,2,0,5,4,3] [] [] t6297 = true := by
  dsimp only [t6297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13896_ok]
  decide +kernel
def t6296 : CertTree := (.dual 10000 [(1111,p 0xb9683913c72905922082),(556,p 0xf2c529048a1082),(1111,p 0x34529438a1082)] [])
theorem t6296_ok : checkTreeNode 12 85 7 [1,0,0,6,0,0,2,0,5,4,3] [] [] t6296 = true := by
  decide +kernel
def t6295 : CertTree := (.advance 9 11 t13895)
theorem t6295_ok : checkTreeNode 12 85 7 [1,0,6,0,0,0,2,0,5,4,3] [] [] t6295 = true := by
  dsimp only [t6295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13895_ok]
  decide +kernel
def t6294 : CertTree := (.conflictDup 0 2 9 11)
theorem t6294_ok : checkTreeNode 12 85 7 [1,6,0,0,0,0,2,0,5,4,3] [] [] t6294 = true := by
  decide +kernel
def t6293 : CertTree := (.dual 48 [(2,p 0x172d072689e6962882),(1,p 0x1725072279a5922082),(2,p 0x1721072279a4922082),(3,p 0x1121071e69638e1882),(1,p 0x421034b10840a1082)] [])
theorem t6293_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,2,0,5,4,3] [6] [] t6293 = true := by
  decide +kernel
def t6292 : CertTree := (.advance 9 11 t13894)
theorem t6292_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,2,0,6,4,3] [] [] t6292 = true := by
  dsimp only [t6292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13894_ok]
  decide +kernel
def t6291 : CertTree := (.dual 10002 [(57,p 0x172d281693972cc52289e3882),(125,p 0x172d281693972cc5227962882),(727,p 0x172d2816939320c51e5962882),(80,p 0x18c61238a1082),(1091,p 0x38a1082),(79,p 0xa1082)] [])
theorem t6291_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,2,6,0,4,3] [] [] t6291 = true := by
  decide +kernel
def t6290 : CertTree := (.dual 10005 [(387,p 0x175cb41c5a0c2d052289e3882),(51,p 0x175ca41c420c21051e58e1882),(77,p 0x5d121071a38e1882),(1109,p 0x5d121071638e1882),(77,p 0x2e421014840a1082),(129,p 0x421010840a1082)] [])
theorem t6290_ok : checkTreeNode 12 85 7 [1,0,0,0,5,6,2,0,0,4,3] [] [] t6290 = true := by
  decide +kernel
def t6289 : CertTree := (.advance 9 11 t13893)
theorem t6289_ok : checkTreeNode 12 85 7 [1,0,0,6,5,0,2,0,0,4,3] [] [] t6289 = true := by
  dsimp only [t6289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13893_ok]
  decide +kernel
def t6288 : CertTree := (.advance 9 11 t13892)
theorem t6288_ok : checkTreeNode 12 85 7 [1,0,6,0,5,0,2,0,0,4,3] [] [] t6288 = true := by
  dsimp only [t6288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13892_ok]
  decide +kernel
def t6287 : CertTree := (.conflictDup 0 2 9 11)
theorem t6287_ok : checkTreeNode 12 85 7 [1,6,0,0,5,0,2,0,0,4,3] [] [] t6287 = true := by
  decide +kernel
def t6286 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t6286_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,2,0,0,4,3] [6] [] t6286 = true := by
  decide +kernel
def t2339 : CertTree := (.dual 10000 [(833,p 0x175cb5245a9055144d2c518828c2),(417,p 0x175cb5245a9055144d24418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t2339_ok : checkTreeNode 12 85 6 [1,3,0,0,0,0,0,2,5,0,0] [] [] t2339 = true := by
  decide +kernel
def t2338 : CertTree := (.dual 9999 [(952,p 0x175d72d2816939344f2c518828c2),(477,p 0x2eb9294912c91c318818c2),(1428,p 0x2e5294)] [])
theorem t2338_ok : checkTreeNode 12 85 6 [1,3,0,0,0,0,5,2,0,0,0] [] [] t2338 = true := by
  decide +kernel
def t2337 : CertTree := (.dual 7 [(1,p 0x175d72d282641cc44d2c418820c2)] [])
theorem t2337_ok : checkTreeNode 12 85 6 [1,3,0,0,0,5,0,2,0,0,0] [] [] t2337 = true := by
  decide +kernel
def t2336 : CertTree := (.dual 9 [(1,p 0x175d72d282a990628d2c518828c2),(1,p 0x5ca528318c),(1,p 0x2e5294)] [])
theorem t2336_ok : checkTreeNode 12 85 6 [1,3,0,0,5,0,0,2,0,0,0] [] [] t2336 = true := by
  decide +kernel
def t2335 : CertTree := (.dual 10000 [(833,p 0x175d72d282a8a231482c518828c2),(417,p 0x175d72d282a8a2314824418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t2335_ok : checkTreeNode 12 85 6 [1,3,0,5,0,0,0,2,0,0,0] [] [] t2335 = true := by
  decide +kernel
def t2334 : CertTree := (.dual 10000 [(833,p 0x175d72d282a8a268a41852082902),(417,p 0x175d72d282a8a268841842082102),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t2334_ok : checkTreeNode 12 85 6 [1,3,5,0,0,0,0,2,0,0,0] [] [] t2334 = true := by
  decide +kernel
def t2333 : CertTree := (.dual 48 [(2,p 0x2ebae5a505d344f34518828c2),(1,p 0x2ebae5a504d13cd2c418820c2),(2,p 0x2ebae5a504513cd24418820c2),(3,p 0xbae5a5244f34b1c318818c2),(1,p 0x172d4a1e6962108),(15,p 0x5ad6)] [])
theorem t2333_ok : checkTreeNode 12 85 6 [1,3,0,0,0,0,0,2,0,0,0] [5] [] t2333 = true := by
  decide +kernel
def t2332 : CertTree := (.branch false t6293 [(1,t6294),(2,t6295),(3,t6296),(4,t6297),(5,t6298),(7,t6299)])
theorem t2332_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,2,0,5,4,3] [] [] t2332 = true := by
  dsimp only [t2332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6293_ok,t6294_ok,t6295_ok,t6296_ok,t6297_ok,t6298_ok,t6299_ok]
  decide +kernel
def t2331 : CertTree := (.conflictDup 6 8 9 11)
theorem t2331_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,2,5,0,4,3] [] [] t2331 = true := by
  decide +kernel
def t2330 : CertTree := (.conflictDup 5 7 9 11)
theorem t2330_ok : checkTreeNode 12 85 6 [1,0,0,0,0,5,2,0,0,4,3] [] [] t2330 = true := by
  decide +kernel
def t2329 : CertTree := (.branch false t6286 [(1,t6287),(2,t6288),(3,t6289),(5,t6290),(7,t6291),(8,t6292)])
theorem t2329_ok : checkTreeNode 12 85 6 [1,0,0,0,5,0,2,0,0,4,3] [] [] t2329 = true := by
  dsimp only [t2329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6286_ok,t6287_ok,t6288_ok,t6289_ok,t6290_ok,t6291_ok,t6292_ok]
  decide +kernel
end Pure12L85
