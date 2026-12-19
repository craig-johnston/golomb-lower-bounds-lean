import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211140 : CertTree := (.conflictDup 2 5 7 11)
theorem t211140_ok : checkTreeNode 12 85 19 [1,7,15,11,5,12,2,18,4,6,3] [] [] t211140 = true := by
  decide +kernel
def t211139 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t211139_ok : checkTreeNode 12 85 19 [1,7,15,11,5,12,2,0,4,6,3] [18] [] t211139 = true := by
  decide +kernel
def t210949 : CertTree := (.branch false t211139 [(7,t211140)])
theorem t210949_ok : checkTreeNode 12 85 18 [1,7,15,11,5,12,2,0,4,6,3] [] [] t210949 = true := by
  dsimp only [t210949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211139_ok,t211140_ok]
  decide +kernel
def t210290 : CertTree := (.advance 4 6 t210949)
theorem t210290_ok : checkTreeNode 12 85 17 [1,7,15,11,5,12,2,0,4,6,3] [] [] t210290 = true := by
  dsimp only [t210290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210949_ok]
  decide +kernel
def t208590 : CertTree := (.conflictDup 3 6 7 11)
theorem t208590_ok : checkTreeNode 12 85 16 [1,7,0,11,5,12,2,15,4,6,3] [] [] t208590 = true := by
  decide +kernel
def t208589 : CertTree := (.advance 3 5 t210290)
theorem t208589_ok : checkTreeNode 12 85 16 [1,7,15,11,5,12,2,0,4,6,3] [] [] t208589 = true := by
  dsimp only [t208589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210290_ok]
  decide +kernel
def t208588 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208588_ok : checkTreeNode 12 85 16 [1,7,0,11,5,12,2,0,4,6,3] [15] [] t208588 = true := by
  decide +kernel
def t208587 : CertTree := (.conflictDup 3 6 7 11)
theorem t208587_ok : checkTreeNode 12 85 16 [1,7,0,5,11,12,2,15,4,6,3] [] [] t208587 = true := by
  decide +kernel
def t208586 : CertTree := (.conflictDup 0 3 4 6)
theorem t208586_ok : checkTreeNode 12 85 16 [1,7,15,5,11,12,2,0,4,6,3] [] [] t208586 = true := by
  decide +kernel
def t208585 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208585_ok : checkTreeNode 12 85 16 [1,7,0,5,11,12,2,0,4,6,3] [15] [] t208585 = true := by
  decide +kernel
def t202762 : CertTree := (.branch false t208588 [(2,t208589),(7,t208590)])
theorem t202762_ok : checkTreeNode 12 85 15 [1,7,0,11,5,12,2,0,4,6,3] [] [] t202762 = true := by
  dsimp only [t202762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208588_ok,t208589_ok,t208590_ok]
  decide +kernel
def t202761 : CertTree := (.conflictDup 0 3 6 9)
theorem t202761_ok : checkTreeNode 12 85 15 [1,7,12,11,5,0,2,14,4,6,3] [] [] t202761 = true := by
  decide +kernel
def t202760 : CertTree := (.conflictDup 3 5 5 7)
theorem t202760_ok : checkTreeNode 12 85 15 [1,7,12,11,5,14,2,0,4,6,3] [] [] t202760 = true := by
  decide +kernel
def t202759 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t202759_ok : checkTreeNode 12 85 15 [1,7,12,11,5,0,2,0,4,6,3] [14] [] t202759 = true := by
  decide +kernel
def t202758 : CertTree := (.conflictDup 1 3 7 9)
theorem t202758_ok : checkTreeNode 12 85 15 [1,7,11,12,5,0,2,14,4,6,3] [] [] t202758 = true := by
  decide +kernel
def t202757 : CertTree := (.conflictDup 0 3 4 6)
theorem t202757_ok : checkTreeNode 12 85 15 [1,7,11,12,5,14,2,0,4,6,3] [] [] t202757 = true := by
  decide +kernel
def t202756 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t202756_ok : checkTreeNode 12 85 15 [1,7,11,12,5,0,2,0,4,6,3] [14] [] t202756 = true := by
  decide +kernel
def t202755 : CertTree := (.branch false t208585 [(2,t208586),(7,t208587)])
theorem t202755_ok : checkTreeNode 12 85 15 [1,7,0,5,11,12,2,0,4,6,3] [] [] t202755 = true := by
  dsimp only [t202755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208585_ok,t208586_ok,t208587_ok]
  decide +kernel
def t202754 : CertTree := (.conflictDup 1 4 7 10)
theorem t202754_ok : checkTreeNode 12 85 15 [1,7,12,5,11,0,2,14,4,6,3] [] [] t202754 = true := by
  decide +kernel
def t202753 : CertTree := (.conflictDup 3 5 5 7)
theorem t202753_ok : checkTreeNode 12 85 15 [1,7,12,5,11,14,2,0,4,6,3] [] [] t202753 = true := by
  decide +kernel
def t202752 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t202752_ok : checkTreeNode 12 85 15 [1,7,12,5,11,0,2,0,4,6,3] [14] [] t202752 = true := by
  decide +kernel
def t202751 : CertTree := (.conflictDup 0 4 7 10)
theorem t202751_ok : checkTreeNode 12 85 15 [1,7,11,5,12,0,2,14,4,6,3] [] [] t202751 = true := by
  decide +kernel
def t202750 : CertTree := (.conflictDup 2 4 5 7)
theorem t202750_ok : checkTreeNode 12 85 15 [1,7,11,5,12,14,2,0,4,6,3] [] [] t202750 = true := by
  decide +kernel
def t202749 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t202749_ok : checkTreeNode 12 85 15 [1,7,11,5,12,0,2,0,4,6,3] [14] [] t202749 = true := by
  decide +kernel
def t189379 : CertTree := (.advance 5 7 t202762)
theorem t189379_ok : checkTreeNode 12 85 14 [1,7,0,11,5,12,2,0,4,6,3] [] [] t189379 = true := by
  dsimp only [t189379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202762_ok]
  decide +kernel
def t189378 : CertTree := (.branch false t202759 [(5,t202760),(7,t202761)])
theorem t189378_ok : checkTreeNode 12 85 14 [1,7,12,11,5,0,2,0,4,6,3] [] [] t189378 = true := by
  dsimp only [t189378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202759_ok,t202760_ok,t202761_ok]
  decide +kernel
def t189377 : CertTree := (.branch false t202756 [(5,t202757),(7,t202758)])
theorem t189377_ok : checkTreeNode 12 85 14 [1,7,11,12,5,0,2,0,4,6,3] [] [] t189377 = true := by
  dsimp only [t189377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202756_ok,t202757_ok,t202758_ok]
  decide +kernel
def t189376 : CertTree := (.advance 5 7 t202755)
theorem t189376_ok : checkTreeNode 12 85 14 [1,7,0,5,11,12,2,0,4,6,3] [] [] t189376 = true := by
  dsimp only [t189376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202755_ok]
  decide +kernel
def t189375 : CertTree := (.branch false t202752 [(5,t202753),(7,t202754)])
theorem t189375_ok : checkTreeNode 12 85 14 [1,7,12,5,11,0,2,0,4,6,3] [] [] t189375 = true := by
  dsimp only [t189375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202752_ok,t202753_ok,t202754_ok]
  decide +kernel
def t189374 : CertTree := (.branch false t202749 [(5,t202750),(7,t202751)])
theorem t189374_ok : checkTreeNode 12 85 14 [1,7,11,5,12,0,2,0,4,6,3] [] [] t189374 = true := by
  dsimp only [t189374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202749_ok,t202750_ok,t202751_ok]
  decide +kernel
def t162962 : CertTree := (.conflictDup 3 5 7 9)
theorem t162962_ok : checkTreeNode 12 85 13 [1,7,0,11,5,0,2,12,4,6,3] [] [] t162962 = true := by
  decide +kernel
def t162961 : CertTree := (.advance 8 11 t189379)
theorem t162961_ok : checkTreeNode 12 85 13 [1,7,0,11,5,12,2,0,4,6,3] [] [] t162961 = true := by
  dsimp only [t162961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189379_ok]
  decide +kernel
def t162960 : CertTree := (.advance 8 11 t189378)
theorem t162960_ok : checkTreeNode 12 85 13 [1,7,12,11,5,0,2,0,4,6,3] [] [] t162960 = true := by
  dsimp only [t162960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189378_ok]
  decide +kernel
def t162959 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t162959_ok : checkTreeNode 12 85 13 [1,7,0,11,5,0,2,0,4,6,3] [12] [] t162959 = true := by
  decide +kernel
def t162958 : CertTree := (.conflictDup 1 3 6 9)
theorem t162958_ok : checkTreeNode 12 85 13 [1,7,11,0,5,0,2,12,4,6,3] [] [] t162958 = true := by
  decide +kernel
def t162957 : CertTree := (.conflictDup 0 3 4 7)
theorem t162957_ok : checkTreeNode 12 85 13 [1,7,11,0,5,12,2,0,4,6,3] [] [] t162957 = true := by
  decide +kernel
def t162956 : CertTree := (.advance 8 11 t189377)
theorem t162956_ok : checkTreeNode 12 85 13 [1,7,11,12,5,0,2,0,4,6,3] [] [] t162956 = true := by
  dsimp only [t162956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189377_ok]
  decide +kernel
def t162955 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t162955_ok : checkTreeNode 12 85 13 [1,7,11,0,5,0,2,0,4,6,3] [12] [] t162955 = true := by
  decide +kernel
def t162954 : CertTree := (.conflictDup 3 5 7 9)
theorem t162954_ok : checkTreeNode 12 85 13 [1,7,0,5,11,0,2,12,4,6,3] [] [] t162954 = true := by
  decide +kernel
def t162953 : CertTree := (.advance 8 11 t189376)
theorem t162953_ok : checkTreeNode 12 85 13 [1,7,0,5,11,12,2,0,4,6,3] [] [] t162953 = true := by
  dsimp only [t162953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189376_ok]
  decide +kernel
def t162952 : CertTree := (.advance 8 11 t189375)
theorem t162952_ok : checkTreeNode 12 85 13 [1,7,12,5,11,0,2,0,4,6,3] [] [] t162952 = true := by
  dsimp only [t162952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189375_ok]
  decide +kernel
def t162951 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t162951_ok : checkTreeNode 12 85 13 [1,7,0,5,11,0,2,0,4,6,3] [12] [] t162951 = true := by
  decide +kernel
def t162950 : CertTree := (.conflictDup 2 4 7 9)
theorem t162950_ok : checkTreeNode 12 85 13 [1,7,11,5,0,0,2,12,4,6,3] [] [] t162950 = true := by
  decide +kernel
def t162949 : CertTree := (.dual 4 [(1,p 0x132507162948),(2,p 0x294a)] [])
theorem t162949_ok : checkTreeNode 12 85 13 [1,7,11,5,0,12,2,0,4,6,3] [] [] t162949 = true := by
  decide +kernel
def t162948 : CertTree := (.advance 8 11 t189374)
theorem t162948_ok : checkTreeNode 12 85 13 [1,7,11,5,12,0,2,0,4,6,3] [] [] t162948 = true := by
  dsimp only [t162948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189374_ok]
  decide +kernel
def t162947 : CertTree := (.dual 48 [(2,p 0x2e5a0e4d11ca40c51852882942),(1,p 0xb9283913c62902946),(2,p 0x5c841c89e3148),(3,p 0x44841c79a2948),(1,p 0x21081a294a)] [])
theorem t162947_ok : checkTreeNode 12 85 13 [1,7,11,5,0,0,2,0,4,6,3] [12] [] t162947 = true := by
  decide +kernel
def t125052 : CertTree := (.conflictDup 6 8 8 11)
theorem t125052_ok : checkTreeNode 12 85 12 [1,7,0,0,5,0,2,11,4,6,3] [] [] t125052 = true := by
  decide +kernel
def t125051 : CertTree := (.conflictDup 5 7 8 11)
theorem t125051_ok : checkTreeNode 12 85 12 [1,7,0,0,5,11,2,0,4,6,3] [] [] t125051 = true := by
  decide +kernel
def t125050 : CertTree := (.branch false t162959 [(2,t162960),(5,t162961),(7,t162962)])
theorem t125050_ok : checkTreeNode 12 85 12 [1,7,0,11,5,0,2,0,4,6,3] [] [] t125050 = true := by
  dsimp only [t125050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162959_ok,t162960_ok,t162961_ok,t162962_ok]
  decide +kernel
def t125049 : CertTree := (.branch false t162955 [(3,t162956),(5,t162957),(7,t162958)])
theorem t125049_ok : checkTreeNode 12 85 12 [1,7,11,0,5,0,2,0,4,6,3] [] [] t125049 = true := by
  dsimp only [t125049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162955_ok,t162956_ok,t162957_ok,t162958_ok]
  decide +kernel
def t125048 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t125048_ok : checkTreeNode 12 85 12 [1,7,0,0,5,0,2,0,4,6,3] [11] [] t125048 = true := by
  decide +kernel
def t125047 : CertTree := (.conflictDup 6 8 8 11)
theorem t125047_ok : checkTreeNode 12 85 12 [1,7,0,5,0,0,2,11,4,6,3] [] [] t125047 = true := by
  decide +kernel
def t125046 : CertTree := (.conflictDup 5 7 8 11)
theorem t125046_ok : checkTreeNode 12 85 12 [1,7,0,5,0,11,2,0,4,6,3] [] [] t125046 = true := by
  decide +kernel
def t125045 : CertTree := (.branch false t162951 [(2,t162952),(5,t162953),(7,t162954)])
theorem t125045_ok : checkTreeNode 12 85 12 [1,7,0,5,11,0,2,0,4,6,3] [] [] t125045 = true := by
  dsimp only [t125045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162951_ok,t162952_ok,t162953_ok,t162954_ok]
  decide +kernel
def t125044 : CertTree := (.branch false t162947 [(4,t162948),(5,t162949),(7,t162950)])
theorem t125044_ok : checkTreeNode 12 85 12 [1,7,11,5,0,0,2,0,4,6,3] [] [] t125044 = true := by
  dsimp only [t125044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162947_ok,t162948_ok,t162949_ok,t162950_ok]
  decide +kernel
def t125043 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t125043_ok : checkTreeNode 12 85 12 [1,7,0,5,0,0,2,0,4,6,3] [11] [] t125043 = true := by
  decide +kernel
def t125042 : CertTree := (.conflictDup 6 8 8 10)
theorem t125042_ok : checkTreeNode 12 85 12 [1,6,0,5,0,8,2,11,4,9,3] [] [] t125042 = true := by
  decide +kernel
def t125041 : CertTree := (.conflictDup 3 5 8 11)
theorem t125041_ok : checkTreeNode 12 85 12 [1,6,0,5,11,8,2,0,4,9,3] [] [] t125041 = true := by
  decide +kernel
def t125040 : CertTree := (.conflictDup 2 4 8 11)
theorem t125040_ok : checkTreeNode 12 85 12 [1,6,11,5,0,8,2,0,4,9,3] [] [] t125040 = true := by
  decide +kernel
def t125039 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t125039_ok : checkTreeNode 12 85 12 [1,6,0,5,0,8,2,0,4,9,3] [11] [] t125039 = true := by
  decide +kernel
def t88178 : CertTree := (.branch false t125048 [(2,t125049),(3,t125050),(5,t125051),(7,t125052)])
theorem t88178_ok : checkTreeNode 12 85 11 [1,7,0,0,5,0,2,0,4,6,3] [] [] t88178 = true := by
  dsimp only [t88178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125048_ok,t125049_ok,t125050_ok,t125051_ok,t125052_ok]
  decide +kernel
def t88177 : CertTree := (.conflictDup 6 8 9 11)
theorem t88177_ok : checkTreeNode 12 85 11 [1,7,0,6,5,0,2,10,4,9,3] [] [] t88177 = true := by
  decide +kernel
def t88176 : CertTree := (.conflictDup 5 7 9 11)
theorem t88176_ok : checkTreeNode 12 85 11 [1,7,0,6,5,10,2,0,4,9,3] [] [] t88176 = true := by
  decide +kernel
def t88175 : CertTree := (.conflictDup 2 4 8 11)
theorem t88175_ok : checkTreeNode 12 85 11 [1,7,10,6,5,0,2,0,4,9,3] [] [] t88175 = true := by
  decide +kernel
def t88174 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t88174_ok : checkTreeNode 12 85 11 [1,7,0,6,5,0,2,0,4,9,3] [10] [] t88174 = true := by
  decide +kernel
def t88173 : CertTree := (.conflictDup 6 8 8 10)
theorem t88173_ok : checkTreeNode 12 85 11 [1,6,0,9,5,0,2,10,4,8,3] [] [] t88173 = true := by
  decide +kernel
def t88172 : CertTree := (.conflictDup 4 6 8 11)
theorem t88172_ok : checkTreeNode 12 85 11 [1,6,0,9,5,10,2,0,4,8,3] [] [] t88172 = true := by
  decide +kernel
def t88171 : CertTree := (.dual 4 [(1,p 0x1325071e398a)] [])
theorem t88171_ok : checkTreeNode 12 85 11 [1,6,10,9,5,0,2,0,4,8,3] [] [] t88171 = true := by
  decide +kernel
def t88170 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t88170_ok : checkTreeNode 12 85 11 [1,6,0,9,5,0,2,0,4,8,3] [10] [] t88170 = true := by
  decide +kernel
def t88169 : CertTree := (.conflictDup 6 8 9 11)
theorem t88169_ok : checkTreeNode 12 85 11 [1,6,8,0,5,0,2,10,4,9,3] [] [] t88169 = true := by
  decide +kernel
def t88168 : CertTree := (.conflictDup 5 7 9 11)
theorem t88168_ok : checkTreeNode 12 85 11 [1,6,8,0,5,10,2,0,4,9,3] [] [] t88168 = true := by
  decide +kernel
def t88167 : CertTree := (.conflictDup 0 3 3 5)
theorem t88167_ok : checkTreeNode 12 85 11 [1,6,8,10,5,0,2,0,4,9,3] [] [] t88167 = true := by
  decide +kernel
def t88166 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t88166_ok : checkTreeNode 12 85 11 [1,6,8,0,5,0,2,0,4,9,3] [10] [] t88166 = true := by
  decide +kernel
def t88165 : CertTree := (.branch false t125043 [(2,t125044),(4,t125045),(5,t125046),(7,t125047)])
theorem t88165_ok : checkTreeNode 12 85 11 [1,7,0,5,0,0,2,0,4,6,3] [] [] t88165 = true := by
  dsimp only [t88165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125043_ok,t125044_ok,t125045_ok,t125046_ok,t125047_ok]
  decide +kernel
def t88164 : CertTree := (.conflictDup 6 8 9 11)
theorem t88164_ok : checkTreeNode 12 85 11 [1,7,0,5,6,0,2,10,4,9,3] [] [] t88164 = true := by
  decide +kernel
def t88163 : CertTree := (.conflictDup 5 7 9 11)
theorem t88163_ok : checkTreeNode 12 85 11 [1,7,0,5,6,10,2,0,4,9,3] [] [] t88163 = true := by
  decide +kernel
def t88162 : CertTree := (.dual 10003 [(714,p 0x2e520e4473143988),(715,p 0x2a4a0e4473143988)] [])
theorem t88162_ok : checkTreeNode 12 85 11 [1,7,10,5,6,0,2,0,4,9,3] [] [] t88162 = true := by
  decide +kernel
def t88161 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t88161_ok : checkTreeNode 12 85 11 [1,7,0,5,6,0,2,0,4,9,3] [10] [] t88161 = true := by
  decide +kernel
def t88160 : CertTree := (.conflictDup 6 8 8 10)
theorem t88160_ok : checkTreeNode 12 85 11 [1,6,0,5,9,0,2,10,4,8,3] [] [] t88160 = true := by
  decide +kernel
def t88159 : CertTree := (.conflictDup 5 7 8 10)
theorem t88159_ok : checkTreeNode 12 85 11 [1,6,0,5,9,10,2,0,4,8,3] [] [] t88159 = true := by
  decide +kernel
def t88158 : CertTree := (.conflictDup 2 4 8 11)
theorem t88158_ok : checkTreeNode 12 85 11 [1,6,10,5,9,0,2,0,4,8,3] [] [] t88158 = true := by
  decide +kernel
def t88157 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t88157_ok : checkTreeNode 12 85 11 [1,6,0,5,9,0,2,0,4,8,3] [10] [] t88157 = true := by
  decide +kernel
def t88156 : CertTree := (.branch false t125039 [(2,t125040),(4,t125041),(7,t125042)])
theorem t88156_ok : checkTreeNode 12 85 11 [1,6,0,5,0,8,2,0,4,9,3] [] [] t88156 = true := by
  dsimp only [t88156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125039_ok,t125040_ok,t125041_ok,t125042_ok]
  decide +kernel
def t52291 : CertTree := (.conflictDup 6 8 9 11)
theorem t52291_ok : checkTreeNode 12 85 10 [1,0,6,0,0,5,2,9,4,8,3] [] [] t52291 = true := by
  decide +kernel
def t52290 : CertTree := (.dual 2501 [(139,p 0x2e5a0e2d0610828f1c83162882),(347,p 0x890838910830e1882)] [])
theorem t52290_ok : checkTreeNode 12 85 10 [1,0,6,0,9,5,2,0,4,8,3] [] [] t52290 = true := by
  decide +kernel
def t52289 : CertTree := (.conflictDup 2 4 8 11)
theorem t52289_ok : checkTreeNode 12 85 10 [1,0,6,9,0,5,2,0,4,8,3] [] [] t52289 = true := by
  decide +kernel
def t52288 : CertTree := (.conflictDup 1 3 8 11)
theorem t52288_ok : checkTreeNode 12 85 10 [1,9,6,0,0,5,2,0,4,8,3] [] [] t52288 = true := by
  decide +kernel
def t52287 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t52287_ok : checkTreeNode 12 85 10 [1,0,6,0,0,5,2,0,4,8,3] [9] [] t52287 = true := by
  decide +kernel
def t52286 : CertTree := (.advance 8 10 t88178)
theorem t52286_ok : checkTreeNode 12 85 10 [1,7,0,0,5,0,2,0,4,6,3] [] [] t52286 = true := by
  dsimp only [t52286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88178_ok]
  decide +kernel
def t52285 : CertTree := (.branch false t88174 [(2,t88175),(5,t88176),(7,t88177)])
theorem t52285_ok : checkTreeNode 12 85 10 [1,7,0,6,5,0,2,0,4,9,3] [] [] t52285 = true := by
  dsimp only [t52285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88174_ok,t88175_ok,t88176_ok,t88177_ok]
  decide +kernel
def t52284 : CertTree := (.conflictDup 3 5 6 8)
theorem t52284_ok : checkTreeNode 12 85 10 [1,7,0,6,5,0,2,9,4,0,3] [] [] t52284 = true := by
  decide +kernel
def t52283 : CertTree := (.conflictDup 3 5 5 7)
theorem t52283_ok : checkTreeNode 12 85 10 [1,7,0,6,5,9,2,0,4,0,3] [] [] t52283 = true := by
  decide +kernel
def t52282 : CertTree := (.dual 10002 [(217,p 0x172d492e4a0e4473143988),(870,p 0x172d492e4a0e4473143188),(217,p 0x172d49264a0e4473143188),(653,p 0xb96a49121071e318a)] [])
theorem t52282_ok : checkTreeNode 12 85 10 [1,7,9,6,5,0,2,0,4,0,3] [] [] t52282 = true := by
  decide +kernel
def t52281 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t52281_ok : checkTreeNode 12 85 10 [1,7,0,6,5,0,2,0,4,0,3] [9] [] t52281 = true := by
  decide +kernel
def t52280 : CertTree := (.conflictDup 6 8 9 11)
theorem t52280_ok : checkTreeNode 12 85 10 [1,6,0,0,5,0,2,9,4,8,3] [] [] t52280 = true := by
  decide +kernel
def t52279 : CertTree := (.conflictDup 5 7 9 11)
theorem t52279_ok : checkTreeNode 12 85 10 [1,6,0,0,5,9,2,0,4,8,3] [] [] t52279 = true := by
  decide +kernel
def t52278 : CertTree := (.branch false t88170 [(2,t88171),(5,t88172),(7,t88173)])
theorem t52278_ok : checkTreeNode 12 85 10 [1,6,0,9,5,0,2,0,4,8,3] [] [] t52278 = true := by
  dsimp only [t52278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88170_ok,t88171_ok,t88172_ok,t88173_ok]
  decide +kernel
def t52277 : CertTree := (.conflictDup 1 3 8 11)
theorem t52277_ok : checkTreeNode 12 85 10 [1,6,9,0,5,0,2,0,4,8,3] [] [] t52277 = true := by
  decide +kernel
def t52276 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t52276_ok : checkTreeNode 12 85 10 [1,6,0,0,5,0,2,0,4,8,3] [9] [] t52276 = true := by
  decide +kernel
def t52275 : CertTree := (.conflictDup 3 5 8 10)
theorem t52275_ok : checkTreeNode 12 85 10 [1,6,0,8,5,0,2,0,4,9,3] [] [] t52275 = true := by
  decide +kernel
def t52274 : CertTree := (.conflictDup 3 5 7 9)
theorem t52274_ok : checkTreeNode 12 85 10 [1,6,0,8,5,0,2,9,4,0,3] [] [] t52274 = true := by
  decide +kernel
def t52273 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(3333,p 0x5294)] [])
theorem t52273_ok : checkTreeNode 12 85 10 [1,6,0,8,5,9,2,0,4,0,3] [] [] t52273 = true := by
  decide +kernel
def t52272 : CertTree := (.dual 10002 [(217,p 0x172d492e4a0e4473143988),(870,p 0x172d492e4a0e4473143188),(217,p 0x172d49264a0e4473143188),(653,p 0xb96a49121071e318a)] [])
theorem t52272_ok : checkTreeNode 12 85 10 [1,6,9,8,5,0,2,0,4,0,3] [] [] t52272 = true := by
  decide +kernel
def t52271 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t52271_ok : checkTreeNode 12 85 10 [1,6,0,8,5,0,2,0,4,0,3] [9] [] t52271 = true := by
  decide +kernel
def t52270 : CertTree := (.branch false t88166 [(3,t88167),(5,t88168),(7,t88169)])
theorem t52270_ok : checkTreeNode 12 85 10 [1,6,8,0,5,0,2,0,4,9,3] [] [] t52270 = true := by
  dsimp only [t52270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88166_ok,t88167_ok,t88168_ok,t88169_ok]
  decide +kernel
def t52269 : CertTree := (.conflictDup 0 3 6 9)
theorem t52269_ok : checkTreeNode 12 85 10 [1,6,8,0,5,0,2,9,4,0,3] [] [] t52269 = true := by
  decide +kernel
def t52268 : CertTree := (.conflictDup 1 3 4 6)
theorem t52268_ok : checkTreeNode 12 85 10 [1,6,8,0,5,9,2,0,4,0,3] [] [] t52268 = true := by
  decide +kernel
def t52267 : CertTree := (.conflictDup 1 3 3 5)
theorem t52267_ok : checkTreeNode 12 85 10 [1,6,8,9,5,0,2,0,4,0,3] [] [] t52267 = true := by
  decide +kernel
def t52266 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t52266_ok : checkTreeNode 12 85 10 [1,6,8,0,5,0,2,0,4,0,3] [9] [] t52266 = true := by
  decide +kernel
def t52265 : CertTree := (.advance 8 10 t88165)
theorem t52265_ok : checkTreeNode 12 85 10 [1,7,0,5,0,0,2,0,4,6,3] [] [] t52265 = true := by
  dsimp only [t52265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88165_ok]
  decide +kernel
def t52264 : CertTree := (.branch false t88161 [(2,t88162),(5,t88163),(7,t88164)])
theorem t52264_ok : checkTreeNode 12 85 10 [1,7,0,5,6,0,2,0,4,9,3] [] [] t52264 = true := by
  dsimp only [t52264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88161_ok,t88162_ok,t88163_ok,t88164_ok]
  decide +kernel
def t52263 : CertTree := (.conflictDup 3 5 6 8)
theorem t52263_ok : checkTreeNode 12 85 10 [1,7,0,5,6,0,2,9,4,0,3] [] [] t52263 = true := by
  decide +kernel
def t52262 : CertTree := (.conflictDup 3 5 5 7)
theorem t52262_ok : checkTreeNode 12 85 10 [1,7,0,5,6,9,2,0,4,0,3] [] [] t52262 = true := by
  decide +kernel
def t52261 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t52261_ok : checkTreeNode 12 85 10 [1,7,9,5,6,0,2,0,4,0,3] [] [] t52261 = true := by
  decide +kernel
def t52260 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t52260_ok : checkTreeNode 12 85 10 [1,7,0,5,6,0,2,0,4,0,3] [9] [] t52260 = true := by
  decide +kernel
def t52259 : CertTree := (.conflictDup 6 8 9 11)
theorem t52259_ok : checkTreeNode 12 85 10 [1,6,0,5,0,0,2,9,4,8,3] [] [] t52259 = true := by
  decide +kernel
def t52258 : CertTree := (.conflictDup 5 7 9 11)
theorem t52258_ok : checkTreeNode 12 85 10 [1,6,0,5,0,9,2,0,4,8,3] [] [] t52258 = true := by
  decide +kernel
def t52257 : CertTree := (.branch false t88157 [(2,t88158),(5,t88159),(7,t88160)])
theorem t52257_ok : checkTreeNode 12 85 10 [1,6,0,5,9,0,2,0,4,8,3] [] [] t52257 = true := by
  dsimp only [t52257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88157_ok,t88158_ok,t88159_ok,t88160_ok]
  decide +kernel
def t52256 : CertTree := (.conflictDup 1 3 8 11)
theorem t52256_ok : checkTreeNode 12 85 10 [1,6,9,5,0,0,2,0,4,8,3] [] [] t52256 = true := by
  decide +kernel
def t52255 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t52255_ok : checkTreeNode 12 85 10 [1,6,0,5,0,0,2,0,4,8,3] [9] [] t52255 = true := by
  decide +kernel
def t52254 : CertTree := (.advance 5 7 t88156)
theorem t52254_ok : checkTreeNode 12 85 10 [1,6,0,5,0,8,2,0,4,9,3] [] [] t52254 = true := by
  dsimp only [t52254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88156_ok]
  decide +kernel
def t52253 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t52253_ok : checkTreeNode 12 85 10 [1,6,0,5,0,8,2,9,4,0,3] [] [] t52253 = true := by
  decide +kernel
def t52252 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(3333,p 0x5294)] [])
theorem t52252_ok : checkTreeNode 12 85 10 [1,6,0,5,9,8,2,0,4,0,3] [] [] t52252 = true := by
  decide +kernel
def t52251 : CertTree := (.dual 4 [(1,p 0xb96a49325071e2948)] [])
theorem t52251_ok : checkTreeNode 12 85 10 [1,6,9,5,0,8,2,0,4,0,3] [] [] t52251 = true := by
  decide +kernel
def t52250 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t52250_ok : checkTreeNode 12 85 10 [1,6,0,5,0,8,2,0,4,0,3] [9] [] t52250 = true := by
  decide +kernel
def t52249 : CertTree := (.conflictDup 3 5 8 10)
theorem t52249_ok : checkTreeNode 12 85 10 [1,6,0,5,8,0,2,0,4,9,3] [] [] t52249 = true := by
  decide +kernel
def t52248 : CertTree := (.conflictDup 3 5 7 9)
theorem t52248_ok : checkTreeNode 12 85 10 [1,6,0,5,8,0,2,9,4,0,3] [] [] t52248 = true := by
  decide +kernel
def t52247 : CertTree := (.dual 4999 [(238,p 0xb96a4972d071683094144a083c718838c2),(238,p 0x2e5a924c941c420c24418820c2),(1667,p 0x5294)] [])
theorem t52247_ok : checkTreeNode 12 85 10 [1,6,0,5,8,9,2,0,4,0,3] [] [] t52247 = true := by
  decide +kernel
def t52246 : CertTree := (.dual 10002 [(217,p 0x172d492e4a0e4473143988),(870,p 0x172d492e4a0e4473143188),(217,p 0x172d49264a0e4473143188),(653,p 0xb96a49121071e318a)] [])
theorem t52246_ok : checkTreeNode 12 85 10 [1,6,9,5,8,0,2,0,4,0,3] [] [] t52246 = true := by
  decide +kernel
def t52245 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t52245_ok : checkTreeNode 12 85 10 [1,6,0,5,8,0,2,0,4,0,3] [9] [] t52245 = true := by
  decide +kernel
def t27533 : CertTree := (.branch false t52287 [(1,t52288),(3,t52289),(4,t52290),(7,t52291)])
theorem t27533_ok : checkTreeNode 12 85 9 [1,0,6,0,0,5,2,0,4,8,3] [] [] t27533 = true := by
  dsimp only [t27533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52287_ok,t52288_ok,t52289_ok,t52290_ok,t52291_ok]
  decide +kernel
def t27532 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t27532_ok : checkTreeNode 12 85 9 [1,0,6,0,0,5,2,8,4,0,3] [] [] t27532 = true := by
  decide +kernel
def t27531 : CertTree := (.dual 10007 [(455,p 0x172d492e5a0e2d061682911c831e3882),(1136,p 0x172d4922420e14840e1882)] [])
theorem t27531_ok : checkTreeNode 12 85 9 [1,0,6,0,8,5,2,0,4,0,3] [] [] t27531 = true := by
  decide +kernel
def t27530 : CertTree := (.dual 10003 [(1429,p 0x172d492a4a0e25061e394814a3122082),(714,p 0x294a0a1082)] [])
theorem t27530_ok : checkTreeNode 12 85 9 [1,0,6,8,0,5,2,0,4,0,3] [] [] t27530 = true := by
  decide +kernel
def t27529 : CertTree := (.dual 10003 [(143,p 0x172d492e5a0e2d062678e41872083902),(1143,p 0x172d49264a0e21061e58841842082102),(643,p 0x2e5a924c841c7922106),(357,p 0xb96a4884207922106)] [])
theorem t27529_ok : checkTreeNode 12 85 9 [1,8,6,0,0,5,2,0,4,0,3] [] [] t27529 = true := by
  decide +kernel
def t27528 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t27528_ok : checkTreeNode 12 85 9 [1,0,6,0,0,5,2,0,4,0,3] [8] [] t27528 = true := by
  decide +kernel
def t27527 : CertTree := (.conflictDup 6 8 8 10)
theorem t27527_ok : checkTreeNode 12 85 9 [1,0,0,7,5,0,2,8,4,6,3] [] [] t27527 = true := by
  decide +kernel
def t27526 : CertTree := (.conflictDup 4 6 8 11)
theorem t27526_ok : checkTreeNode 12 85 9 [1,0,0,7,5,8,2,0,4,6,3] [] [] t27526 = true := by
  decide +kernel
def t27525 : CertTree := (.dual 10000 [(833,p 0x2e5a0e448314398818c3162882),(834,p 0x890838f18c50e1882)] [])
theorem t27525_ok : checkTreeNode 12 85 9 [1,0,8,7,5,0,2,0,4,6,3] [] [] t27525 = true := by
  decide +kernel
def t27524 : CertTree := (.conflictDup 0 2 9 11)
theorem t27524_ok : checkTreeNode 12 85 9 [1,8,0,7,5,0,2,0,4,6,3] [] [] t27524 = true := by
  decide +kernel
def t27523 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t27523_ok : checkTreeNode 12 85 9 [1,0,0,7,5,0,2,0,4,6,3] [8] [] t27523 = true := by
  decide +kernel
def t27522 : CertTree := (.advance 9 11 t52286)
theorem t27522_ok : checkTreeNode 12 85 9 [1,7,0,0,5,0,2,0,4,6,3] [] [] t27522 = true := by
  dsimp only [t27522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52286_ok]
  decide +kernel
def t27521 : CertTree := (.branch false t52281 [(2,t52282),(5,t52283),(7,t52284),(9,t52285)])
theorem t27521_ok : checkTreeNode 12 85 9 [1,7,0,6,5,0,2,0,4,0,3] [] [] t27521 = true := by
  dsimp only [t27521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52281_ok,t52282_ok,t52283_ok,t52284_ok,t52285_ok]
  decide +kernel
def t27520 : CertTree := (.branch false t52276 [(2,t52277),(3,t52278),(5,t52279),(7,t52280)])
theorem t27520_ok : checkTreeNode 12 85 9 [1,6,0,0,5,0,2,0,4,8,3] [] [] t27520 = true := by
  dsimp only [t27520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52276_ok,t52277_ok,t52278_ok,t52279_ok,t52280_ok]
  decide +kernel
def t27519 : CertTree := (.dual 10 [(1,p 0x172d4916a40b51c992628f2c518828c2),(1,p 0xa52818c6),(1,p 0x5294)] [])
theorem t27519_ok : checkTreeNode 12 85 9 [1,6,0,0,5,0,2,8,4,0,3] [] [] t27519 = true := by
  decide +kernel
def t27518 : CertTree := (.dual 10006 [(417,p 0x172d492e5a0e2d061682933c718838c2),(1250,p 0x5cb524890838b1c318818c2)] [])
theorem t27518_ok : checkTreeNode 12 85 9 [1,6,0,0,5,8,2,0,4,0,3] [] [] t27518 = true := by
  decide +kernel
def t27517 : CertTree := (.branch false t52271 [(2,t52272),(5,t52273),(7,t52274),(9,t52275)])
theorem t27517_ok : checkTreeNode 12 85 9 [1,6,0,8,5,0,2,0,4,0,3] [] [] t27517 = true := by
  dsimp only [t27517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52271_ok,t52272_ok,t52273_ok,t52274_ok,t52275_ok]
  decide +kernel
def t27516 : CertTree := (.branch false t52266 [(3,t52267),(5,t52268),(7,t52269),(9,t52270)])
theorem t27516_ok : checkTreeNode 12 85 9 [1,6,8,0,5,0,2,0,4,0,3] [] [] t27516 = true := by
  dsimp only [t27516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52266_ok,t52267_ok,t52268_ok,t52269_ok,t52270_ok]
  decide +kernel
def t27515 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t27515_ok : checkTreeNode 12 85 9 [1,6,0,0,5,0,2,0,4,0,3] [8] [] t27515 = true := by
  decide +kernel
def t27514 : CertTree := (.advance 9 11 t52265)
theorem t27514_ok : checkTreeNode 12 85 9 [1,7,0,5,0,0,2,0,4,6,3] [] [] t27514 = true := by
  dsimp only [t27514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52265_ok]
  decide +kernel
def t27513 : CertTree := (.branch false t52260 [(2,t52261),(5,t52262),(7,t52263),(9,t52264)])
theorem t27513_ok : checkTreeNode 12 85 9 [1,7,0,5,6,0,2,0,4,0,3] [] [] t27513 = true := by
  dsimp only [t27513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52260_ok,t52261_ok,t52262_ok,t52263_ok,t52264_ok]
  decide +kernel
def t27512 : CertTree := (.branch false t52255 [(2,t52256),(4,t52257),(5,t52258),(7,t52259)])
theorem t27512_ok : checkTreeNode 12 85 9 [1,6,0,5,0,0,2,0,4,8,3] [] [] t27512 = true := by
  dsimp only [t27512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52255_ok,t52256_ok,t52257_ok,t52258_ok,t52259_ok]
  decide +kernel
def t27511 : CertTree := (.dual 10002 [(417,p 0x172d4916a40b51c9a2394834518828c2),(500,p 0x172d4916a40b51c9a239482c418820c2),(333,p 0x172d4916a40b51c89a29482c418820c2)] [])
theorem t27511_ok : checkTreeNode 12 85 9 [1,6,0,5,0,0,2,8,4,0,3] [] [] t27511 = true := by
  decide +kernel
def t27510 : CertTree := (.branch false t52250 [(2,t52251),(4,t52252),(7,t52253),(9,t52254)])
theorem t27510_ok : checkTreeNode 12 85 9 [1,6,0,5,0,8,2,0,4,0,3] [] [] t27510 = true := by
  dsimp only [t27510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52250_ok,t52251_ok,t52252_ok,t52253_ok,t52254_ok]
  decide +kernel
def t27509 : CertTree := (.branch false t52245 [(2,t52246),(5,t52247),(7,t52248),(9,t52249)])
theorem t27509_ok : checkTreeNode 12 85 9 [1,6,0,5,8,0,2,0,4,0,3] [] [] t27509 = true := by
  dsimp only [t27509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52245_ok,t52246_ok,t52247_ok,t52248_ok,t52249_ok]
  decide +kernel
def t27508 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c79e2948)] [])
theorem t27508_ok : checkTreeNode 12 85 9 [1,6,8,5,0,0,2,0,4,0,3] [] [] t27508 = true := by
  decide +kernel
def t27507 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t27507_ok : checkTreeNode 12 85 9 [1,6,0,5,0,0,2,0,4,0,3] [8] [] t27507 = true := by
  decide +kernel
def t13863 : CertTree := (.branch false t27528 [(1,t27529),(3,t27530),(4,t27531),(7,t27532),(9,t27533)])
theorem t13863_ok : checkTreeNode 12 85 8 [1,0,6,0,0,5,2,0,4,0,3] [] [] t13863 = true := by
  dsimp only [t13863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27528_ok,t27529_ok,t27530_ok,t27531_ok,t27532_ok,t27533_ok]
  decide +kernel
def t13862 : CertTree := (.conflictDup 6 8 9 11)
theorem t13862_ok : checkTreeNode 12 85 8 [1,0,0,0,5,0,2,7,4,6,3] [] [] t13862 = true := by
  decide +kernel
def t13861 : CertTree := (.conflictDup 5 7 9 11)
theorem t13861_ok : checkTreeNode 12 85 8 [1,0,0,0,5,7,2,0,4,6,3] [] [] t13861 = true := by
  decide +kernel
def t13860 : CertTree := (.branch false t27523 [(1,t27524),(2,t27525),(5,t27526),(7,t27527)])
theorem t13860_ok : checkTreeNode 12 85 8 [1,0,0,7,5,0,2,0,4,6,3] [] [] t13860 = true := by
  dsimp only [t13860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27523_ok,t27524_ok,t27525_ok,t27526_ok,t27527_ok]
  decide +kernel
def t13859 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t13859_ok : checkTreeNode 12 85 8 [1,0,7,0,5,0,2,0,4,6,3] [] [] t13859 = true := by
  decide +kernel
def t13858 : CertTree := (.advance 0 2 t27522)
theorem t13858_ok : checkTreeNode 12 85 8 [1,7,0,0,5,0,2,0,4,6,3] [] [] t13858 = true := by
  dsimp only [t13858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27522_ok]
  decide +kernel
def t13857 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t13857_ok : checkTreeNode 12 85 8 [1,0,0,0,5,0,2,0,4,6,3] [7] [] t13857 = true := by
  decide +kernel
def t13856 : CertTree := (.conflictDup 3 5 8 10)
theorem t13856_ok : checkTreeNode 12 85 8 [1,0,0,6,5,0,2,0,4,7,3] [] [] t13856 = true := by
  decide +kernel
def t13855 : CertTree := (.conflictDup 3 5 7 9)
theorem t13855_ok : checkTreeNode 12 85 8 [1,0,0,6,5,0,2,7,4,0,3] [] [] t13855 = true := by
  decide +kernel
def t13854 : CertTree := (.dual 10006 [(417,p 0x172d492e5a0e2d0616828941079e3882),(1250,p 0x2e5a9244841c38e1882)] [])
theorem t13854_ok : checkTreeNode 12 85 8 [1,0,0,6,5,7,2,0,4,0,3] [] [] t13854 = true := by
  decide +kernel
def t13853 : CertTree := (.dual 10002 [(213,p 0xb96a4972d0726398a1cc4162882),(425,p 0xb96a4972d0722398a1cc4162882),(213,p 0xb96a4972d0722398a1cc4162082),(426,p 0xb96a493250722398a1cc4122082),(425,p 0x5a941cc60a1082)] [])
theorem t13853_ok : checkTreeNode 12 85 8 [1,0,7,6,5,0,2,0,4,0,3] [] [] t13853 = true := by
  decide +kernel
def t13852 : CertTree := (.advance 0 2 t27521)
theorem t13852_ok : checkTreeNode 12 85 8 [1,7,0,6,5,0,2,0,4,0,3] [] [] t13852 = true := by
  dsimp only [t13852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27521_ok]
  decide +kernel
def t13851 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t13851_ok : checkTreeNode 12 85 8 [1,0,0,6,5,0,2,0,4,0,3] [7] [] t13851 = true := by
  decide +kernel
def t13850 : CertTree := (.branch false t27515 [(2,t27516),(3,t27517),(5,t27518),(7,t27519),(9,t27520)])
theorem t13850_ok : checkTreeNode 12 85 8 [1,6,0,0,5,0,2,0,4,0,3] [] [] t13850 = true := by
  dsimp only [t13850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27515_ok,t27516_ok,t27517_ok,t27518_ok,t27519_ok,t27520_ok]
  decide +kernel
def t13849 : CertTree := (.conflictDup 6 8 9 11)
theorem t13849_ok : checkTreeNode 12 85 8 [1,0,0,5,0,0,2,7,4,6,3] [] [] t13849 = true := by
  decide +kernel
def t13848 : CertTree := (.conflictDup 5 7 9 11)
theorem t13848_ok : checkTreeNode 12 85 8 [1,0,0,5,0,7,2,0,4,6,3] [] [] t13848 = true := by
  decide +kernel
def t13847 : CertTree := (.dual 10 [(1,p 0x5cb41c98e62873105962882),(1,p 0x731838a1082)] [])
theorem t13847_ok : checkTreeNode 12 85 8 [1,0,0,5,7,0,2,0,4,6,3] [] [] t13847 = true := by
  decide +kernel
def t13846 : CertTree := (.dual 9998 [(342,p 0x5cb41c99e39481ca3162882),(548,p 0x5cb41c89e394814a3122082),(411,p 0x4c941c79a294814a3122082),(754,p 0xf14a50a1082)] [])
theorem t13846_ok : checkTreeNode 12 85 8 [1,0,7,5,0,0,2,0,4,6,3] [] [] t13846 = true := by
  decide +kernel
def t13845 : CertTree := (.advance 0 2 t27514)
theorem t13845_ok : checkTreeNode 12 85 8 [1,7,0,5,0,0,2,0,4,6,3] [] [] t13845 = true := by
  dsimp only [t13845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27514_ok]
  decide +kernel
def t13844 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t13844_ok : checkTreeNode 12 85 8 [1,0,0,5,0,0,2,0,4,6,3] [7] [] t13844 = true := by
  decide +kernel
def t13843 : CertTree := (.dual 40 [(1,p 0x5cb41c5a0c4472907962882),(3,p 0x5ca41c4a0c3c72905922082),(4,p 0x529448a1082),(3,p 0x14a50a1082)] [])
theorem t13843_ok : checkTreeNode 12 85 8 [1,0,0,5,0,6,2,0,4,7,3] [] [] t13843 = true := by
  decide +kernel
def t13842 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t13842_ok : checkTreeNode 12 85 8 [1,0,0,5,0,6,2,7,4,0,3] [] [] t13842 = true := by
  decide +kernel
def t13841 : CertTree := (.dual 10006 [(417,p 0x172d492e5a0e2d0616828941079e3882),(1250,p 0x2e5a9244841c38e1882)] [])
theorem t13841_ok : checkTreeNode 12 85 8 [1,0,0,5,7,6,2,0,4,0,3] [] [] t13841 = true := by
  decide +kernel
def t13840 : CertTree := (.dual 9999 [(417,p 0x172d492e520e25061e39481ca3122082),(520,p 0x172d492e4a0e21061e314814a3122082),(521,p 0x172d49264a0e21061e314814a3122082),(625,p 0x1729490a1082)] [])
theorem t13840_ok : checkTreeNode 12 85 8 [1,0,7,5,0,6,2,0,4,0,3] [] [] t13840 = true := by
  decide +kernel
def t13839 : CertTree := (.conflictDup 0 2 5 7)
theorem t13839_ok : checkTreeNode 12 85 8 [1,7,0,5,0,6,2,0,4,0,3] [] [] t13839 = true := by
  decide +kernel
def t13838 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t13838_ok : checkTreeNode 12 85 8 [1,0,0,5,0,6,2,0,4,0,3] [7] [] t13838 = true := by
  decide +kernel
def t13837 : CertTree := (.conflictDup 3 5 8 10)
theorem t13837_ok : checkTreeNode 12 85 8 [1,0,0,5,6,0,2,0,4,7,3] [] [] t13837 = true := by
  decide +kernel
def t13836 : CertTree := (.conflictDup 3 5 7 9)
theorem t13836_ok : checkTreeNode 12 85 8 [1,0,0,5,6,0,2,7,4,0,3] [] [] t13836 = true := by
  decide +kernel
def t13835 : CertTree := (.dual 10006 [(417,p 0x172d492e5a0e2d0616828941079e3882),(1250,p 0x2e5a9244841c38e1882)] [])
theorem t13835_ok : checkTreeNode 12 85 8 [1,0,0,5,6,7,2,0,4,0,3] [] [] t13835 = true := by
  decide +kernel
def t13834 : CertTree := (.dual 10002 [(213,p 0xb96a4972d0726398a1cc4162882),(425,p 0xb96a4972d0722398a1cc4162882),(213,p 0xb96a4972d0722398a1cc4162082),(426,p 0xb96a493250722398a1cc4122082),(425,p 0x5a941cc60a1082)] [])
theorem t13834_ok : checkTreeNode 12 85 8 [1,0,7,5,6,0,2,0,4,0,3] [] [] t13834 = true := by
  decide +kernel
def t13833 : CertTree := (.advance 0 2 t27513)
theorem t13833_ok : checkTreeNode 12 85 8 [1,7,0,5,6,0,2,0,4,0,3] [] [] t13833 = true := by
  dsimp only [t13833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27513_ok]
  decide +kernel
def t13832 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t13832_ok : checkTreeNode 12 85 8 [1,0,0,5,6,0,2,0,4,0,3] [7] [] t13832 = true := by
  decide +kernel
def t13831 : CertTree := (.branch false t27507 [(2,t27508),(4,t27509),(5,t27510),(7,t27511),(9,t27512)])
theorem t13831_ok : checkTreeNode 12 85 8 [1,6,0,5,0,0,2,0,4,0,3] [] [] t13831 = true := by
  dsimp only [t13831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27507_ok,t27508_ok,t27509_ok,t27510_ok,t27511_ok,t27512_ok]
  decide +kernel
def t6263 : CertTree := (.dual 10000 [(714,p 0xb96838b41879e7922082),(179,p 0xb92838941879248e1882),(1518,p 0x69238a1082),(982,p 0x1238a1082)] [])
theorem t6263_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,2,0,4,6,3] [] [] t6263 = true := by
  decide +kernel
def t6262 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c89e6962882),(1,p 0xb96a48b52079a5922082),(2,p 0xb96a48b52079a4922082),(3,p 0x5cb52469638e1882),(1,p 0x16a50b10840a1082)] [])
theorem t6262_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,2,6,4,0,3] [] [] t6262 = true := by
  decide +kernel
def t6261 : CertTree := (.dual 10005 [(327,p 0x2e5a925cb41c5a0c29052279e3882),(390,p 0x2e5a925cb41c520c21051e6922082),(93,p 0x2e5a9221081238e1882),(841,p 0x2d4a1238a1082),(841,p 0xa52838a1082)] [])
theorem t6261_ok : checkTreeNode 12 85 7 [1,0,0,0,6,5,2,0,4,0,3] [] [] t6261 = true := by
  decide +kernel
def t6260 : CertTree := (.dual 10000 [(288,p 0x2e5a925ca41c4a0c3c72905922082),(1058,p 0x2e5a9254941c4a0c3c72905922082),(577,p 0xb96a48529438a1082),(385,p 0x294a0a1082)] [])
theorem t6260_ok : checkTreeNode 12 85 7 [1,0,0,6,0,5,2,0,4,0,3] [] [] t6260 = true := by
  decide +kernel
def t6259 : CertTree := (.advance 5 7 t13863)
theorem t6259_ok : checkTreeNode 12 85 7 [1,0,6,0,0,5,2,0,4,0,3] [] [] t6259 = true := by
  dsimp only [t6259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13863_ok]
  decide +kernel
def t6258 : CertTree := (.conflictDup 0 2 5 7)
theorem t6258_ok : checkTreeNode 12 85 7 [1,6,0,0,0,5,2,0,4,0,3] [] [] t6258 = true := by
  decide +kernel
def t6257 : CertTree := (.dual 48 [(2,p 0x5cb524b96838941889e6962882),(1,p 0x5cb524b92838841879a5922082),(2,p 0x5cb524b90838841879a4922082),(3,p 0x2e5a9244841c69638e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t6257_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,2,0,4,0,3] [6] [] t6257 = true := by
  decide +kernel
def t6256 : CertTree := (.branch false t13857 [(1,t13858),(2,t13859),(3,t13860),(5,t13861),(7,t13862)])
theorem t6256_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,2,0,4,6,3] [] [] t6256 = true := by
  dsimp only [t6256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13857_ok,t13858_ok,t13859_ok,t13860_ok,t13861_ok,t13862_ok]
  decide +kernel
def t6255 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39320c51e6962882),(1,p 0x172d4916a4111cc51a5922082),(2,p 0x172d4916a4111cc51a4922082),(3,p 0xb96a48f18c51638e1882),(1,p 0xb528318c10840a1082)] [])
theorem t6255_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,2,6,4,0,3] [] [] t6255 = true := by
  decide +kernel
def t6254 : CertTree := (.dual 10005 [(327,p 0x2e5a925cb41c5a0c29052279e3882),(390,p 0x2e5a925cb41c520c21051e6922082),(93,p 0x2e5a9221081238e1882),(841,p 0x2d4a1238a1082),(841,p 0xa52838a1082)] [])
theorem t6254_ok : checkTreeNode 12 85 7 [1,0,0,0,5,6,2,0,4,0,3] [] [] t6254 = true := by
  decide +kernel
def t6253 : CertTree := (.branch false t13851 [(1,t13852),(2,t13853),(5,t13854),(7,t13855),(9,t13856)])
theorem t6253_ok : checkTreeNode 12 85 7 [1,0,0,6,5,0,2,0,4,0,3] [] [] t6253 = true := by
  dsimp only [t6253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13851_ok,t13852_ok,t13853_ok,t13854_ok,t13855_ok,t13856_ok]
  decide +kernel
def t6252 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t6252_ok : checkTreeNode 12 85 7 [1,0,6,0,5,0,2,0,4,0,3] [] [] t6252 = true := by
  decide +kernel
def t6251 : CertTree := (.advance 0 2 t13850)
theorem t6251_ok : checkTreeNode 12 85 7 [1,6,0,0,5,0,2,0,4,0,3] [] [] t6251 = true := by
  dsimp only [t6251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13850_ok]
  decide +kernel
def t6250 : CertTree := (.dual 48 [(2,p 0x5cb524b96839320c51e6962882),(1,p 0x5cb524b9283911cc51a5922082),(2,p 0x5cb524b9083911cc51a4922082),(3,p 0x5cb524890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t6250_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,2,0,4,0,3] [6] [] t6250 = true := by
  decide +kernel
def t6249 : CertTree := (.branch false t13844 [(1,t13845),(2,t13846),(4,t13847),(5,t13848),(7,t13849)])
theorem t6249_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,2,0,4,6,3] [] [] t6249 = true := by
  dsimp only [t6249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13844_ok,t13845_ok,t13846_ok,t13847_ok,t13848_ok,t13849_ok]
  decide +kernel
def t6248 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a3934472906962882),(1,p 0x172d4916a4113c62905922082),(2,p 0x172d4916a4113c62904922082),(3,p 0xb96a48f34529038e1882),(1,p 0x16a50d14a50a1082)] [])
theorem t6248_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,2,6,4,0,3] [] [] t6248 = true := by
  decide +kernel
def t6247 : CertTree := (.branch false t13838 [(1,t13839),(2,t13840),(4,t13841),(7,t13842),(9,t13843)])
theorem t6247_ok : checkTreeNode 12 85 7 [1,0,0,5,0,6,2,0,4,0,3] [] [] t6247 = true := by
  dsimp only [t6247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13838_ok,t13839_ok,t13840_ok,t13841_ok,t13842_ok,t13843_ok]
  decide +kernel
def t6246 : CertTree := (.branch false t13832 [(1,t13833),(2,t13834),(5,t13835),(7,t13836),(9,t13837)])
theorem t6246_ok : checkTreeNode 12 85 7 [1,0,0,5,6,0,2,0,4,0,3] [] [] t6246 = true := by
  dsimp only [t6246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13832_ok,t13833_ok,t13834_ok,t13835_ok,t13836_ok,t13837_ok]
  decide +kernel
def t6245 : CertTree := (.dual 10000 [(568,p 0x2e5a925cb41ca9e39481ca3162882),(341,p 0x2e5a925c941c89e314814a3122082),(341,p 0x2e5a924c941c79a294814a3122082),(341,p 0xb96a48f14a50e1882)] [])
theorem t6245_ok : checkTreeNode 12 85 7 [1,0,6,5,0,0,2,0,4,0,3] [] [] t6245 = true := by
  decide +kernel
def t6244 : CertTree := (.advance 0 2 t13831)
theorem t6244_ok : checkTreeNode 12 85 7 [1,6,0,5,0,0,2,0,4,0,3] [] [] t6244 = true := by
  dsimp only [t6244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13831_ok]
  decide +kernel
def t6243 : CertTree := (.dual 48 [(2,p 0x5cb524b9683934472906962882),(1,p 0x5cb524b9283913c62905922082),(2,p 0x5cb524b9083913c62904922082),(3,p 0x5cb524890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t6243_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,2,0,4,0,3] [6] [] t6243 = true := by
  decide +kernel
def t2323 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d472689e6962882),(1,p 0x2e5a922d482279a5922082),(2,p 0x2e5a922d482279a4922082),(3,p 0x172d491e69638e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t2323_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,2,5,4,0,3] [] [] t2323 = true := by
  decide +kernel
def t2322 : CertTree := (.branch false t6257 [(1,t6258),(2,t6259),(3,t6260),(4,t6261),(7,t6262),(9,t6263)])
theorem t2322_ok : checkTreeNode 12 85 6 [1,0,0,0,0,5,2,0,4,0,3] [] [] t2322 = true := by
  dsimp only [t2322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6257_ok,t6258_ok,t6259_ok,t6260_ok,t6261_ok,t6262_ok,t6263_ok]
  decide +kernel
def t2321 : CertTree := (.branch false t6250 [(1,t6251),(2,t6252),(3,t6253),(5,t6254),(7,t6255),(9,t6256)])
theorem t2321_ok : checkTreeNode 12 85 6 [1,0,0,0,5,0,2,0,4,0,3] [] [] t2321 = true := by
  dsimp only [t2321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6250_ok,t6251_ok,t6252_ok,t6253_ok,t6254_ok,t6255_ok,t6256_ok]
  decide +kernel
def t2320 : CertTree := (.branch false t6243 [(1,t6244),(2,t6245),(4,t6246),(5,t6247),(7,t6248),(9,t6249)])
theorem t2320_ok : checkTreeNode 12 85 6 [1,0,0,5,0,0,2,0,4,0,3] [] [] t2320 = true := by
  dsimp only [t2320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6243_ok,t6244_ok,t6245_ok,t6246_ok,t6247_ok,t6248_ok,t6249_ok]
  decide +kernel
end Pure12L85
