import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210237 : CertTree := (.conflictDup 0 4 7 11)
theorem t210237_ok : checkTreeNode 12 85 17 [1,2,10,16,8,7,11,6,14,5,4] [] [] t210237 = true := by
  decide +kernel
def t210236 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210236_ok : checkTreeNode 12 85 17 [1,2,10,0,8,7,11,6,14,5,4] [16] [] t210236 = true := by
  decide +kernel
def t210235 : CertTree := (.conflictDup 3 6 8 11)
theorem t210235_ok : checkTreeNode 12 85 17 [1,2,11,10,7,8,12,6,16,5,4] [] [] t210235 = true := by
  decide +kernel
def t210234 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210234_ok : checkTreeNode 12 85 17 [1,2,11,10,7,8,12,6,0,5,4] [16] [] t210234 = true := by
  decide +kernel
def t208411 : CertTree := (.conflictDup 2 4 8 11)
theorem t208411_ok : checkTreeNode 12 85 16 [1,4,7,15,2,14,10,8,13,6,3] [] [] t208411 = true := by
  decide +kernel
def t208410 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t208410_ok : checkTreeNode 12 85 16 [1,4,7,0,2,14,10,8,13,6,3] [15] [] t208410 = true := by
  decide +kernel
def t208223 : CertTree := (.branch false t210236 [(3,t210237)])
theorem t208223_ok : checkTreeNode 12 85 16 [1,2,10,0,8,7,11,6,14,5,4] [] [] t208223 = true := by
  dsimp only [t208223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210236_ok,t210237_ok]
  decide +kernel
def t208222 : CertTree := (.branch false t210234 [(8,t210235)])
theorem t208222_ok : checkTreeNode 12 85 16 [1,2,11,10,7,8,12,6,0,5,4] [] [] t208222 = true := by
  dsimp only [t208222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210234_ok,t210235_ok]
  decide +kernel
def t202177 : CertTree := (.branch false t208410 [(3,t208411)])
theorem t202177_ok : checkTreeNode 12 85 15 [1,4,7,0,2,14,10,8,13,6,3] [] [] t202177 = true := by
  dsimp only [t202177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208410_ok,t208411_ok]
  decide +kernel
def t202176 : CertTree := (.conflictDup 1 5 7 10)
theorem t202176_ok : checkTreeNode 12 85 15 [1,4,7,14,2,0,10,8,13,6,3] [] [] t202176 = true := by
  decide +kernel
def t202175 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t202175_ok : checkTreeNode 12 85 15 [1,4,7,0,2,0,10,8,13,6,3] [14] [] t202175 = true := by
  decide +kernel
def t202174 : CertTree := (.conflictDup 5 7 8 11)
theorem t202174_ok : checkTreeNode 12 85 15 [1,4,7,0,2,13,10,8,14,6,3] [] [] t202174 = true := by
  decide +kernel
def t202173 : CertTree := (.conflictDup 2 5 5 7)
theorem t202173_ok : checkTreeNode 12 85 15 [1,4,7,14,2,13,10,8,0,6,3] [] [] t202173 = true := by
  decide +kernel
def t202172 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t202172_ok : checkTreeNode 12 85 15 [1,4,7,0,2,13,10,8,0,6,3] [14] [] t202172 = true := by
  decide +kernel
def t202171 : CertTree := (.conflictDup 4 6 8 10)
theorem t202171_ok : checkTreeNode 12 85 15 [1,4,7,0,2,14,8,13,10,6,3] [] [] t202171 = true := by
  decide +kernel
def t202170 : CertTree := (.conflictDup 3 5 8 10)
theorem t202170_ok : checkTreeNode 12 85 15 [1,4,7,14,2,0,8,13,10,6,3] [] [] t202170 = true := by
  decide +kernel
def t202169 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t202169_ok : checkTreeNode 12 85 15 [1,4,7,0,2,0,8,13,10,6,3] [14] [] t202169 = true := by
  decide +kernel
def t202168 : CertTree := (.conflictDup 5 7 8 11)
theorem t202168_ok : checkTreeNode 12 85 15 [1,4,7,0,2,14,8,10,13,6,3] [] [] t202168 = true := by
  decide +kernel
def t202167 : CertTree := (.conflictDup 2 5 7 9)
theorem t202167_ok : checkTreeNode 12 85 15 [1,4,7,14,2,0,8,10,13,6,3] [] [] t202167 = true := by
  decide +kernel
def t202166 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t202166_ok : checkTreeNode 12 85 15 [1,4,7,0,2,0,8,10,13,6,3] [14] [] t202166 = true := by
  decide +kernel
def t202165 : CertTree := (.conflictDup 4 7 8 11)
theorem t202165_ok : checkTreeNode 12 85 15 [1,4,7,0,2,13,8,10,14,6,3] [] [] t202165 = true := by
  decide +kernel
def t202164 : CertTree := (.conflictDup 2 4 5 7)
theorem t202164_ok : checkTreeNode 12 85 15 [1,4,7,14,2,13,8,10,0,6,3] [] [] t202164 = true := by
  decide +kernel
def t202163 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t202163_ok : checkTreeNode 12 85 15 [1,4,7,0,2,13,8,10,0,6,3] [14] [] t202163 = true := by
  decide +kernel
def t201863 : CertTree := (.advance 4 6 t208223)
theorem t201863_ok : checkTreeNode 12 85 15 [1,2,10,0,8,7,11,6,14,5,4] [] [] t201863 = true := by
  dsimp only [t201863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208223_ok]
  decide +kernel
def t201862 : CertTree := (.conflictDup 2 4 5 8)
theorem t201862_ok : checkTreeNode 12 85 15 [1,2,10,14,8,7,11,6,0,5,4] [] [] t201862 = true := by
  decide +kernel
def t201861 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201861_ok : checkTreeNode 12 85 15 [1,2,10,0,8,7,11,6,0,5,4] [14] [] t201861 = true := by
  decide +kernel
def t201860 : CertTree := (.conflictDup 1 4 8 11)
theorem t201860_ok : checkTreeNode 12 85 15 [1,2,10,11,8,7,0,6,14,5,4] [] [] t201860 = true := by
  decide +kernel
def t201859 : CertTree := (.conflictDup 2 4 5 7)
theorem t201859_ok : checkTreeNode 12 85 15 [1,2,10,11,8,7,14,6,0,5,4] [] [] t201859 = true := by
  decide +kernel
def t201858 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t201858_ok : checkTreeNode 12 85 15 [1,2,10,11,8,7,0,6,0,5,4] [14] [] t201858 = true := by
  decide +kernel
def t201857 : CertTree := (.advance 4 6 t208222)
theorem t201857_ok : checkTreeNode 12 85 15 [1,2,11,10,7,8,12,6,0,5,4] [] [] t201857 = true := by
  dsimp only [t201857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208222_ok]
  decide +kernel
def t201856 : CertTree := (.conflictDup 5 7 8 10)
theorem t201856_ok : checkTreeNode 12 85 15 [1,2,10,0,7,8,11,6,14,5,4] [] [] t201856 = true := by
  decide +kernel
def t201855 : CertTree := (.conflictDup 1 4 4 7)
theorem t201855_ok : checkTreeNode 12 85 15 [1,2,10,14,7,8,11,6,0,5,4] [] [] t201855 = true := by
  decide +kernel
def t201854 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201854_ok : checkTreeNode 12 85 15 [1,2,10,0,7,8,11,6,0,5,4] [14] [] t201854 = true := by
  decide +kernel
def t201853 : CertTree := (.conflictDup 1 4 8 11)
theorem t201853_ok : checkTreeNode 12 85 15 [1,2,10,11,7,8,0,6,14,5,4] [] [] t201853 = true := by
  decide +kernel
def t201852 : CertTree := (.conflictDup 2 5 5 8)
theorem t201852_ok : checkTreeNode 12 85 15 [1,2,10,11,7,8,14,6,0,5,4] [] [] t201852 = true := by
  decide +kernel
def t201851 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t201851_ok : checkTreeNode 12 85 15 [1,2,10,11,7,8,0,6,0,5,4] [14] [] t201851 = true := by
  decide +kernel
def t188103 : CertTree := (.branch false t202175 [(3,t202176),(5,t202177)])
theorem t188103_ok : checkTreeNode 12 85 14 [1,4,7,0,2,0,10,8,13,6,3] [] [] t188103 = true := by
  dsimp only [t188103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202175_ok,t202176_ok,t202177_ok]
  decide +kernel
def t188102 : CertTree := (.branch false t202172 [(3,t202173),(8,t202174)])
theorem t188102_ok : checkTreeNode 12 85 14 [1,4,7,0,2,13,10,8,0,6,3] [] [] t188102 = true := by
  dsimp only [t188102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202172_ok,t202173_ok,t202174_ok]
  decide +kernel
def t188101 : CertTree := (.dual 11 [(1,p 0x5cb4a04a4e4473143188),(1,p 0x2e4a503c73143188)] [])
theorem t188101_ok : checkTreeNode 12 85 14 [1,4,7,13,2,0,10,8,0,6,3] [] [] t188101 = true := by
  decide +kernel
def t188100 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t188100_ok : checkTreeNode 12 85 14 [1,4,7,0,2,0,10,8,0,6,3] [13] [] t188100 = true := by
  decide +kernel
def t188099 : CertTree := (.branch false t202169 [(3,t202170),(5,t202171)])
theorem t188099_ok : checkTreeNode 12 85 14 [1,4,7,0,2,0,8,13,10,6,3] [] [] t188099 = true := by
  dsimp only [t188099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202169_ok,t202170_ok,t202171_ok]
  decide +kernel
def t188098 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t188098_ok : checkTreeNode 12 85 14 [1,4,7,0,2,13,8,0,10,6,3] [] [] t188098 = true := by
  decide +kernel
def t188097 : CertTree := (.dual 10 [(1,p 0x2e520e3c73143988),(1,p 0x1321071e398a)] [])
theorem t188097_ok : checkTreeNode 12 85 14 [1,4,7,13,2,0,8,0,10,6,3] [] [] t188097 = true := by
  decide +kernel
def t188096 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t188096_ok : checkTreeNode 12 85 14 [1,4,7,0,2,0,8,0,10,6,3] [13] [] t188096 = true := by
  decide +kernel
def t188095 : CertTree := (.branch false t202166 [(3,t202167),(5,t202168)])
theorem t188095_ok : checkTreeNode 12 85 14 [1,4,7,0,2,0,8,10,13,6,3] [] [] t188095 = true := by
  dsimp only [t188095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202166_ok,t202167_ok,t202168_ok]
  decide +kernel
def t188094 : CertTree := (.branch false t202163 [(3,t202164),(8,t202165)])
theorem t188094_ok : checkTreeNode 12 85 14 [1,4,7,0,2,13,8,10,0,6,3] [] [] t188094 = true := by
  dsimp only [t188094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202163_ok,t202164_ok,t202165_ok]
  decide +kernel
def t188093 : CertTree := (.dual 11 [(1,p 0x5cb4a04a4e4473143188),(1,p 0x2e4a503c73143188)] [])
theorem t188093_ok : checkTreeNode 12 85 14 [1,4,7,13,2,0,8,10,0,6,3] [] [] t188093 = true := by
  decide +kernel
def t188092 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t188092_ok : checkTreeNode 12 85 14 [1,4,7,0,2,0,8,10,0,6,3] [13] [] t188092 = true := by
  decide +kernel
def t187324 : CertTree := (.branch false t201861 [(3,t201862),(8,t201863)])
theorem t187324_ok : checkTreeNode 12 85 14 [1,2,10,0,8,7,11,6,0,5,4] [] [] t187324 = true := by
  dsimp only [t187324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201861_ok,t201862_ok,t201863_ok]
  decide +kernel
def t187323 : CertTree := (.branch false t201858 [(6,t201859),(8,t201860)])
theorem t187323_ok : checkTreeNode 12 85 14 [1,2,10,11,8,7,0,6,0,5,4] [] [] t187323 = true := by
  dsimp only [t187323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201858_ok,t201859_ok,t201860_ok]
  decide +kernel
def t187322 : CertTree := (.advance 0 3 t201857)
theorem t187322_ok : checkTreeNode 12 85 14 [1,2,11,10,7,8,12,6,0,5,4] [] [] t187322 = true := by
  dsimp only [t187322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201857_ok]
  decide +kernel
def t187321 : CertTree := (.branch false t201854 [(3,t201855),(8,t201856)])
theorem t187321_ok : checkTreeNode 12 85 14 [1,2,10,0,7,8,11,6,0,5,4] [] [] t187321 = true := by
  dsimp only [t187321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201854_ok,t201855_ok,t201856_ok]
  decide +kernel
def t187320 : CertTree := (.branch false t201851 [(6,t201852),(8,t201853)])
theorem t187320_ok : checkTreeNode 12 85 14 [1,2,10,11,7,8,0,6,0,5,4] [] [] t187320 = true := by
  dsimp only [t187320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201851_ok,t201852_ok,t201853_ok]
  decide +kernel
def t160917 : CertTree := (.branch false t188100 [(3,t188101),(5,t188102),(8,t188103)])
theorem t160917_ok : checkTreeNode 12 85 13 [1,4,7,0,2,0,10,8,0,6,3] [] [] t160917 = true := by
  dsimp only [t160917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188100_ok,t188101_ok,t188102_ok,t188103_ok]
  decide +kernel
def t160916 : CertTree := (.branch false t188096 [(3,t188097),(5,t188098),(7,t188099)])
theorem t160916_ok : checkTreeNode 12 85 13 [1,4,7,0,2,0,8,0,10,6,3] [] [] t160916 = true := by
  dsimp only [t160916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188096_ok,t188097_ok,t188098_ok,t188099_ok]
  decide +kernel
def t160915 : CertTree := (.branch false t188092 [(3,t188093),(5,t188094),(8,t188095)])
theorem t160915_ok : checkTreeNode 12 85 13 [1,4,7,0,2,0,8,10,0,6,3] [] [] t160915 = true := by
  dsimp only [t160915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188092_ok,t188093_ok,t188094_ok,t188095_ok]
  decide +kernel
def t159732 : CertTree := (.conflictDup 5 7 8 10)
theorem t159732_ok : checkTreeNode 12 85 13 [1,2,0,11,8,10,7,6,12,5,4] [] [] t159732 = true := by
  decide +kernel
def t159731 : CertTree := (.conflictDup 2 4 5 8)
theorem t159731_ok : checkTreeNode 12 85 13 [1,2,12,11,8,10,7,6,0,5,4] [] [] t159731 = true := by
  decide +kernel
def t159730 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159730_ok : checkTreeNode 12 85 13 [1,2,0,11,8,10,7,6,0,5,4] [12] [] t159730 = true := by
  decide +kernel
def t159729 : CertTree := (.conflictDup 4 6 8 11)
theorem t159729_ok : checkTreeNode 12 85 13 [1,2,0,10,8,12,7,6,11,5,4] [] [] t159729 = true := by
  decide +kernel
def t159728 : CertTree := (.conflictDup 2 4 7 10)
theorem t159728_ok : checkTreeNode 12 85 13 [1,2,12,10,8,0,7,6,11,5,4] [] [] t159728 = true := by
  decide +kernel
def t159727 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159727_ok : checkTreeNode 12 85 13 [1,2,0,10,8,0,7,6,11,5,4] [12] [] t159727 = true := by
  decide +kernel
def t159726 : CertTree := (.conflictDup 4 6 8 11)
theorem t159726_ok : checkTreeNode 12 85 13 [1,2,0,8,11,10,7,6,12,5,4] [] [] t159726 = true := by
  decide +kernel
def t159725 : CertTree := (.conflictDup 0 4 5 8)
theorem t159725_ok : checkTreeNode 12 85 13 [1,2,12,8,11,10,7,6,0,5,4] [] [] t159725 = true := by
  decide +kernel
def t159724 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159724_ok : checkTreeNode 12 85 13 [1,2,0,8,11,10,7,6,0,5,4] [12] [] t159724 = true := by
  decide +kernel
def t159723 : CertTree := (.conflictDup 4 6 7 10)
theorem t159723_ok : checkTreeNode 12 85 13 [1,2,0,8,10,12,7,6,11,5,4] [] [] t159723 = true := by
  decide +kernel
def t159722 : CertTree := (.conflictDup 2 4 8 11)
theorem t159722_ok : checkTreeNode 12 85 13 [1,2,12,8,10,0,7,6,11,5,4] [] [] t159722 = true := by
  decide +kernel
def t159721 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159721_ok : checkTreeNode 12 85 13 [1,2,0,8,10,0,7,6,11,5,4] [12] [] t159721 = true := by
  decide +kernel
def t159720 : CertTree := (.conflictDup 5 7 8 10)
theorem t159720_ok : checkTreeNode 12 85 13 [1,2,0,11,8,7,10,6,12,5,4] [] [] t159720 = true := by
  decide +kernel
def t159719 : CertTree := (.conflictDup 2 4 5 8)
theorem t159719_ok : checkTreeNode 12 85 13 [1,2,12,11,8,7,10,6,0,5,4] [] [] t159719 = true := by
  decide +kernel
def t159718 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159718_ok : checkTreeNode 12 85 13 [1,2,0,11,8,7,10,6,0,5,4] [12] [] t159718 = true := by
  decide +kernel
def t159717 : CertTree := (.conflictDup 5 7 8 10)
theorem t159717_ok : checkTreeNode 12 85 13 [1,2,11,0,8,7,10,6,12,5,4] [] [] t159717 = true := by
  decide +kernel
def t159716 : CertTree := (.conflictDup 2 4 5 8)
theorem t159716_ok : checkTreeNode 12 85 13 [1,2,11,12,8,7,10,6,0,5,4] [] [] t159716 = true := by
  decide +kernel
def t159715 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t159715_ok : checkTreeNode 12 85 13 [1,2,11,0,8,7,10,6,0,5,4] [12] [] t159715 = true := by
  decide +kernel
def t159714 : CertTree := (.conflictDup 3 5 6 8)
theorem t159714_ok : checkTreeNode 12 85 13 [1,2,0,10,8,7,12,6,11,5,4] [] [] t159714 = true := by
  decide +kernel
def t159713 : CertTree := (.conflictDup 2 4 7 10)
theorem t159713_ok : checkTreeNode 12 85 13 [1,2,12,10,8,7,0,6,11,5,4] [] [] t159713 = true := by
  decide +kernel
def t159712 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t159712_ok : checkTreeNode 12 85 13 [1,2,0,10,8,7,0,6,11,5,4] [12] [] t159712 = true := by
  decide +kernel
def t159711 : CertTree := (.conflictDup 2 4 8 11)
theorem t159711_ok : checkTreeNode 12 85 13 [1,2,11,10,8,7,0,6,12,5,4] [] [] t159711 = true := by
  decide +kernel
def t159710 : CertTree := (.conflictDup 3 5 6 8)
theorem t159710_ok : checkTreeNode 12 85 13 [1,2,11,10,8,7,12,6,0,5,4] [] [] t159710 = true := by
  decide +kernel
def t159709 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t159709_ok : checkTreeNode 12 85 13 [1,2,11,10,8,7,0,6,0,5,4] [12] [] t159709 = true := by
  decide +kernel
def t159708 : CertTree := (.advance 0 3 t187324)
theorem t159708_ok : checkTreeNode 12 85 13 [1,2,10,0,8,7,11,6,0,5,4] [] [] t159708 = true := by
  dsimp only [t159708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187324_ok]
  decide +kernel
def t159707 : CertTree := (.advance 0 3 t187323)
theorem t159707_ok : checkTreeNode 12 85 13 [1,2,10,11,8,7,0,6,0,5,4] [] [] t159707 = true := by
  dsimp only [t159707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187323_ok]
  decide +kernel
def t159706 : CertTree := (.conflictDup 4 6 8 11)
theorem t159706_ok : checkTreeNode 12 85 13 [1,2,0,8,12,7,11,6,10,5,4] [] [] t159706 = true := by
  decide +kernel
def t159705 : CertTree := (.conflictDup 0 3 8 10)
theorem t159705_ok : checkTreeNode 12 85 13 [1,2,12,8,0,7,11,6,10,5,4] [] [] t159705 = true := by
  decide +kernel
def t159704 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159704_ok : checkTreeNode 12 85 13 [1,2,0,8,0,7,11,6,10,5,4] [12] [] t159704 = true := by
  decide +kernel
def t159703 : CertTree := (.conflictDup 5 7 8 10)
theorem t159703_ok : checkTreeNode 12 85 13 [1,2,0,8,11,7,10,6,12,5,4] [] [] t159703 = true := by
  decide +kernel
def t159702 : CertTree := (.conflictDup 0 4 5 8)
theorem t159702_ok : checkTreeNode 12 85 13 [1,2,12,8,11,7,10,6,0,5,4] [] [] t159702 = true := by
  decide +kernel
def t159701 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159701_ok : checkTreeNode 12 85 13 [1,2,0,8,11,7,10,6,0,5,4] [12] [] t159701 = true := by
  decide +kernel
def t159700 : CertTree := (.conflictDup 1 4 8 11)
theorem t159700_ok : checkTreeNode 12 85 13 [1,2,11,8,0,7,10,6,12,5,4] [] [] t159700 = true := by
  decide +kernel
def t159699 : CertTree := (.conflictDup 2 4 4 6)
theorem t159699_ok : checkTreeNode 12 85 13 [1,2,11,8,12,7,10,6,0,5,4] [] [] t159699 = true := by
  decide +kernel
def t159698 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t159698_ok : checkTreeNode 12 85 13 [1,2,11,8,0,7,10,6,0,5,4] [12] [] t159698 = true := by
  decide +kernel
def t159697 : CertTree := (.conflictDup 1 4 8 11)
theorem t159697_ok : checkTreeNode 12 85 13 [1,2,11,8,10,7,0,6,12,5,4] [] [] t159697 = true := by
  decide +kernel
def t159696 : CertTree := (.conflictDup 3 5 6 8)
theorem t159696_ok : checkTreeNode 12 85 13 [1,2,11,8,10,7,12,6,0,5,4] [] [] t159696 = true := by
  decide +kernel
def t159695 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t159695_ok : checkTreeNode 12 85 13 [1,2,11,8,10,7,0,6,0,5,4] [12] [] t159695 = true := by
  decide +kernel
def t159694 : CertTree := (.conflictDup 4 6 8 11)
theorem t159694_ok : checkTreeNode 12 85 13 [1,2,0,11,7,12,8,6,10,5,4] [] [] t159694 = true := by
  decide +kernel
def t159693 : CertTree := (.conflictDup 0 3 8 10)
theorem t159693_ok : checkTreeNode 12 85 13 [1,2,12,11,7,0,8,6,10,5,4] [] [] t159693 = true := by
  decide +kernel
def t159692 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159692_ok : checkTreeNode 12 85 13 [1,2,0,11,7,0,8,6,10,5,4] [12] [] t159692 = true := by
  decide +kernel
def t159691 : CertTree := (.conflictDup 3 5 8 10)
theorem t159691_ok : checkTreeNode 12 85 13 [1,2,0,10,7,11,8,6,12,5,4] [] [] t159691 = true := by
  decide +kernel
def t159690 : CertTree := (.conflictDup 1 3 6 8)
theorem t159690_ok : checkTreeNode 12 85 13 [1,2,12,10,7,11,8,6,0,5,4] [] [] t159690 = true := by
  decide +kernel
def t159689 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159689_ok : checkTreeNode 12 85 13 [1,2,0,10,7,11,8,6,0,5,4] [12] [] t159689 = true := by
  decide +kernel
def t159688 : CertTree := (.conflictDup 5 7 7 9)
theorem t159688_ok : checkTreeNode 12 85 13 [1,2,11,0,7,8,10,6,12,5,4] [] [] t159688 = true := by
  decide +kernel
def t159687 : CertTree := (.conflictDup 1 4 4 7)
theorem t159687_ok : checkTreeNode 12 85 13 [1,2,11,12,7,8,10,6,0,5,4] [] [] t159687 = true := by
  decide +kernel
def t159686 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t159686_ok : checkTreeNode 12 85 13 [1,2,11,0,7,8,10,6,0,5,4] [12] [] t159686 = true := by
  decide +kernel
def t159685 : CertTree := (.conflictDup 2 4 8 11)
theorem t159685_ok : checkTreeNode 12 85 13 [1,2,11,10,7,8,0,6,12,5,4] [] [] t159685 = true := by
  decide +kernel
def t159684 : CertTree := (.advance 1 3 t187322)
theorem t159684_ok : checkTreeNode 12 85 13 [1,2,11,10,7,8,12,6,0,5,4] [] [] t159684 = true := by
  dsimp only [t159684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187322_ok]
  decide +kernel
def t159683 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t159683_ok : checkTreeNode 12 85 13 [1,2,11,10,7,8,0,6,0,5,4] [12] [] t159683 = true := by
  decide +kernel
def t159682 : CertTree := (.advance 0 3 t187321)
theorem t159682_ok : checkTreeNode 12 85 13 [1,2,10,0,7,8,11,6,0,5,4] [] [] t159682 = true := by
  dsimp only [t159682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187321_ok]
  decide +kernel
def t159681 : CertTree := (.advance 0 3 t187320)
theorem t159681_ok : checkTreeNode 12 85 13 [1,2,10,11,7,8,0,6,0,5,4] [] [] t159681 = true := by
  dsimp only [t159681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187320_ok]
  decide +kernel
def t159680 : CertTree := (.conflictDup 5 7 8 11)
theorem t159680_ok : checkTreeNode 12 85 13 [1,2,0,8,7,11,10,6,12,5,4] [] [] t159680 = true := by
  decide +kernel
def t159679 : CertTree := (.conflictDup 2 5 5 8)
theorem t159679_ok : checkTreeNode 12 85 13 [1,2,12,8,7,11,10,6,0,5,4] [] [] t159679 = true := by
  decide +kernel
def t159678 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159678_ok : checkTreeNode 12 85 13 [1,2,0,8,7,11,10,6,0,5,4] [12] [] t159678 = true := by
  decide +kernel
def t122636 : CertTree := (.advance 0 3 t160917)
theorem t122636_ok : checkTreeNode 12 85 12 [1,4,7,0,2,0,10,8,0,6,3] [] [] t122636 = true := by
  dsimp only [t122636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160917_ok]
  decide +kernel
def t122635 : CertTree := (.advance 0 3 t160916)
theorem t122635_ok : checkTreeNode 12 85 12 [1,4,7,0,2,0,8,0,10,6,3] [] [] t122635 = true := by
  dsimp only [t122635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160916_ok]
  decide +kernel
def t122634 : CertTree := (.advance 0 3 t160915)
theorem t122634_ok : checkTreeNode 12 85 12 [1,4,7,0,2,0,8,10,0,6,3] [] [] t122634 = true := by
  dsimp only [t122634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160915_ok]
  decide +kernel
def t121106 : CertTree := (.dual 9 [(1,p 0xf24418820c2),(1,p 0xb1c318818c2)] [])
theorem t121106_ok : checkTreeNode 12 85 12 [1,2,0,0,10,8,7,6,11,5,4] [] [] t121106 = true := by
  decide +kernel
def t121105 : CertTree := (.conflictDup 3 5 5 8)
theorem t121105_ok : checkTreeNode 12 85 12 [1,2,0,11,10,8,7,6,0,5,4] [] [] t121105 = true := by
  decide +kernel
def t121104 : CertTree := (.conflictDup 1 3 6 8)
theorem t121104_ok : checkTreeNode 12 85 12 [1,2,11,0,10,8,7,6,0,5,4] [] [] t121104 = true := by
  decide +kernel
def t121103 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t121103_ok : checkTreeNode 12 85 12 [1,2,0,0,10,8,7,6,0,5,4] [11] [] t121103 = true := by
  decide +kernel
def t121102 : CertTree := (.dual 6 [(1,p 0x22314824418820c2)] [])
theorem t121102_ok : checkTreeNode 12 85 12 [1,2,0,10,0,8,7,6,11,5,4] [] [] t121102 = true := by
  decide +kernel
def t121101 : CertTree := (.conflictDup 3 5 5 8)
theorem t121101_ok : checkTreeNode 12 85 12 [1,2,0,10,11,8,7,6,0,5,4] [] [] t121101 = true := by
  decide +kernel
def t121100 : CertTree := (.conflictDup 1 3 6 8)
theorem t121100_ok : checkTreeNode 12 85 12 [1,2,11,10,0,8,7,6,0,5,4] [] [] t121100 = true := by
  decide +kernel
def t121099 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121099_ok : checkTreeNode 12 85 12 [1,2,0,10,0,8,7,6,0,5,4] [11] [] t121099 = true := by
  decide +kernel
def t121098 : CertTree := (.conflictDup 4 6 8 11)
theorem t121098_ok : checkTreeNode 12 85 12 [1,2,0,0,8,11,7,6,10,5,4] [] [] t121098 = true := by
  decide +kernel
def t121097 : CertTree := (.conflictDup 3 5 8 11)
theorem t121097_ok : checkTreeNode 12 85 12 [1,2,0,11,8,0,7,6,10,5,4] [] [] t121097 = true := by
  decide +kernel
def t121096 : CertTree := (.conflictDup 1 3 6 8)
theorem t121096_ok : checkTreeNode 12 85 12 [1,2,11,0,8,0,7,6,10,5,4] [] [] t121096 = true := by
  decide +kernel
def t121095 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t121095_ok : checkTreeNode 12 85 12 [1,2,0,0,8,0,7,6,10,5,4] [11] [] t121095 = true := by
  decide +kernel
def t121094 : CertTree := (.conflictDup 5 7 7 9)
theorem t121094_ok : checkTreeNode 12 85 12 [1,2,0,0,8,10,7,6,11,5,4] [] [] t121094 = true := by
  decide +kernel
def t121093 : CertTree := (.branch false t159730 [(2,t159731),(8,t159732)])
theorem t121093_ok : checkTreeNode 12 85 12 [1,2,0,11,8,10,7,6,0,5,4] [] [] t121093 = true := by
  dsimp only [t121093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159730_ok,t159731_ok,t159732_ok]
  decide +kernel
def t121092 : CertTree := (.conflictDup 1 3 6 8)
theorem t121092_ok : checkTreeNode 12 85 12 [1,2,11,0,8,10,7,6,0,5,4] [] [] t121092 = true := by
  decide +kernel
def t121091 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t121091_ok : checkTreeNode 12 85 12 [1,2,0,0,8,10,7,6,0,5,4] [11] [] t121091 = true := by
  decide +kernel
def t121090 : CertTree := (.branch false t159727 [(2,t159728),(5,t159729)])
theorem t121090_ok : checkTreeNode 12 85 12 [1,2,0,10,8,0,7,6,11,5,4] [] [] t121090 = true := by
  dsimp only [t121090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159727_ok,t159728_ok,t159729_ok]
  decide +kernel
def t121089 : CertTree := (.conflictDup 3 5 5 7)
theorem t121089_ok : checkTreeNode 12 85 12 [1,2,0,10,8,11,7,6,0,5,4] [] [] t121089 = true := by
  decide +kernel
def t121088 : CertTree := (.conflictDup 1 3 6 8)
theorem t121088_ok : checkTreeNode 12 85 12 [1,2,11,10,8,0,7,6,0,5,4] [] [] t121088 = true := by
  decide +kernel
def t121087 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t121087_ok : checkTreeNode 12 85 12 [1,2,0,10,8,0,7,6,0,5,4] [11] [] t121087 = true := by
  decide +kernel
def t121086 : CertTree := (.conflictDup 5 7 7 9)
theorem t121086_ok : checkTreeNode 12 85 12 [1,2,0,8,0,10,7,6,11,5,4] [] [] t121086 = true := by
  decide +kernel
def t121085 : CertTree := (.branch false t159724 [(2,t159725),(8,t159726)])
theorem t121085_ok : checkTreeNode 12 85 12 [1,2,0,8,11,10,7,6,0,5,4] [] [] t121085 = true := by
  dsimp only [t121085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159724_ok,t159725_ok,t159726_ok]
  decide +kernel
def t121084 : CertTree := (.conflictDup 1 3 6 8)
theorem t121084_ok : checkTreeNode 12 85 12 [1,2,11,8,0,10,7,6,0,5,4] [] [] t121084 = true := by
  decide +kernel
def t121083 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121083_ok : checkTreeNode 12 85 12 [1,2,0,8,0,10,7,6,0,5,4] [11] [] t121083 = true := by
  decide +kernel
def t121082 : CertTree := (.branch false t159721 [(2,t159722),(5,t159723)])
theorem t121082_ok : checkTreeNode 12 85 12 [1,2,0,8,10,0,7,6,11,5,4] [] [] t121082 = true := by
  dsimp only [t121082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159721_ok,t159722_ok,t159723_ok]
  decide +kernel
def t121081 : CertTree := (.conflictDup 3 5 5 7)
theorem t121081_ok : checkTreeNode 12 85 12 [1,2,0,8,10,11,7,6,0,5,4] [] [] t121081 = true := by
  decide +kernel
def t121080 : CertTree := (.conflictDup 1 3 6 8)
theorem t121080_ok : checkTreeNode 12 85 12 [1,2,11,8,10,0,7,6,0,5,4] [] [] t121080 = true := by
  decide +kernel
def t121079 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t121079_ok : checkTreeNode 12 85 12 [1,2,0,8,10,0,7,6,0,5,4] [11] [] t121079 = true := by
  decide +kernel
def t121078 : CertTree := (.conflictDup 4 6 7 9)
theorem t121078_ok : checkTreeNode 12 85 12 [1,2,0,0,10,7,8,6,11,5,4] [] [] t121078 = true := by
  decide +kernel
def t121077 : CertTree := (.conflictDup 3 5 5 8)
theorem t121077_ok : checkTreeNode 12 85 12 [1,2,0,11,10,7,8,6,0,5,4] [] [] t121077 = true := by
  decide +kernel
def t121076 : CertTree := (.conflictDup 0 3 6 8)
theorem t121076_ok : checkTreeNode 12 85 12 [1,2,11,0,10,7,8,6,0,5,4] [] [] t121076 = true := by
  decide +kernel
def t121075 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t121075_ok : checkTreeNode 12 85 12 [1,2,0,0,10,7,8,6,0,5,4] [11] [] t121075 = true := by
  decide +kernel
def t121074 : CertTree := (.dual 6 [(1,p 0x22314824418820c2)] [])
theorem t121074_ok : checkTreeNode 12 85 12 [1,2,0,10,0,7,8,6,11,5,4] [] [] t121074 = true := by
  decide +kernel
def t121073 : CertTree := (.conflictDup 3 5 5 8)
theorem t121073_ok : checkTreeNode 12 85 12 [1,2,0,10,11,7,8,6,0,5,4] [] [] t121073 = true := by
  decide +kernel
def t121072 : CertTree := (.conflictDup 0 3 6 8)
theorem t121072_ok : checkTreeNode 12 85 12 [1,2,11,10,0,7,8,6,0,5,4] [] [] t121072 = true := by
  decide +kernel
def t121071 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121071_ok : checkTreeNode 12 85 12 [1,2,0,10,0,7,8,6,0,5,4] [11] [] t121071 = true := by
  decide +kernel
def t121070 : CertTree := (.conflictDup 6 8 8 10)
theorem t121070_ok : checkTreeNode 12 85 12 [1,2,0,0,8,7,10,6,11,5,4] [] [] t121070 = true := by
  decide +kernel
def t121069 : CertTree := (.branch false t159718 [(2,t159719),(8,t159720)])
theorem t121069_ok : checkTreeNode 12 85 12 [1,2,0,11,8,7,10,6,0,5,4] [] [] t121069 = true := by
  dsimp only [t121069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159718_ok,t159719_ok,t159720_ok]
  decide +kernel
def t121068 : CertTree := (.branch false t159715 [(3,t159716),(8,t159717)])
theorem t121068_ok : checkTreeNode 12 85 12 [1,2,11,0,8,7,10,6,0,5,4] [] [] t121068 = true := by
  dsimp only [t121068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159715_ok,t159716_ok,t159717_ok]
  decide +kernel
def t121067 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t121067_ok : checkTreeNode 12 85 12 [1,2,0,0,8,7,10,6,0,5,4] [11] [] t121067 = true := by
  decide +kernel
def t121066 : CertTree := (.branch false t159712 [(2,t159713),(6,t159714)])
theorem t121066_ok : checkTreeNode 12 85 12 [1,2,0,10,8,7,0,6,11,5,4] [] [] t121066 = true := by
  dsimp only [t121066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159712_ok,t159713_ok,t159714_ok]
  decide +kernel
def t121065 : CertTree := (.conflictDup 3 5 5 7)
theorem t121065_ok : checkTreeNode 12 85 12 [1,2,0,10,8,7,11,6,0,5,4] [] [] t121065 = true := by
  decide +kernel
def t121064 : CertTree := (.branch false t159709 [(6,t159710),(8,t159711)])
theorem t121064_ok : checkTreeNode 12 85 12 [1,2,11,10,8,7,0,6,0,5,4] [] [] t121064 = true := by
  dsimp only [t121064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159709_ok,t159710_ok,t159711_ok]
  decide +kernel
def t121063 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t121063_ok : checkTreeNode 12 85 12 [1,2,0,10,8,7,0,6,0,5,4] [11] [] t121063 = true := by
  decide +kernel
def t121062 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t121062_ok : checkTreeNode 12 85 12 [1,2,10,0,8,7,0,6,11,5,4] [] [] t121062 = true := by
  decide +kernel
def t121061 : CertTree := (.advance 1 3 t159708)
theorem t121061_ok : checkTreeNode 12 85 12 [1,2,10,0,8,7,11,6,0,5,4] [] [] t121061 = true := by
  dsimp only [t121061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159708_ok]
  decide +kernel
def t121060 : CertTree := (.advance 1 3 t159707)
theorem t121060_ok : checkTreeNode 12 85 12 [1,2,10,11,8,7,0,6,0,5,4] [] [] t121060 = true := by
  dsimp only [t121060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159707_ok]
  decide +kernel
def t121059 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t121059_ok : checkTreeNode 12 85 12 [1,2,10,0,8,7,0,6,0,5,4] [11] [] t121059 = true := by
  decide +kernel
def t121058 : CertTree := (.branch false t159704 [(2,t159705),(4,t159706)])
theorem t121058_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,11,6,10,5,4] [] [] t121058 = true := by
  dsimp only [t121058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159704_ok,t159705_ok,t159706_ok]
  decide +kernel
def t121057 : CertTree := (.conflictDup 3 5 8 11)
theorem t121057_ok : checkTreeNode 12 85 12 [1,2,0,8,11,7,0,6,10,5,4] [] [] t121057 = true := by
  decide +kernel
def t121056 : CertTree := (.conflictDup 2 4 8 11)
theorem t121056_ok : checkTreeNode 12 85 12 [1,2,11,8,0,7,0,6,10,5,4] [] [] t121056 = true := by
  decide +kernel
def t121055 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121055_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,0,6,10,5,4] [11] [] t121055 = true := by
  decide +kernel
def t121054 : CertTree := (.conflictDup 6 8 8 10)
theorem t121054_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,10,6,11,5,4] [] [] t121054 = true := by
  decide +kernel
def t121053 : CertTree := (.branch false t159701 [(2,t159702),(8,t159703)])
theorem t121053_ok : checkTreeNode 12 85 12 [1,2,0,8,11,7,10,6,0,5,4] [] [] t121053 = true := by
  dsimp only [t121053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159701_ok,t159702_ok,t159703_ok]
  decide +kernel
def t121052 : CertTree := (.branch false t159698 [(4,t159699),(8,t159700)])
theorem t121052_ok : checkTreeNode 12 85 12 [1,2,11,8,0,7,10,6,0,5,4] [] [] t121052 = true := by
  dsimp only [t121052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159698_ok,t159699_ok,t159700_ok]
  decide +kernel
def t121051 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121051_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,10,6,0,5,4] [11] [] t121051 = true := by
  decide +kernel
def t121050 : CertTree := (.conflictDup 4 6 7 9)
theorem t121050_ok : checkTreeNode 12 85 12 [1,2,0,8,10,7,0,6,11,5,4] [] [] t121050 = true := by
  decide +kernel
def t121049 : CertTree := (.conflictDup 4 6 6 8)
theorem t121049_ok : checkTreeNode 12 85 12 [1,2,0,8,10,7,11,6,0,5,4] [] [] t121049 = true := by
  decide +kernel
def t121048 : CertTree := (.branch false t159695 [(6,t159696),(8,t159697)])
theorem t121048_ok : checkTreeNode 12 85 12 [1,2,11,8,10,7,0,6,0,5,4] [] [] t121048 = true := by
  dsimp only [t121048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159695_ok,t159696_ok,t159697_ok]
  decide +kernel
def t121047 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t121047_ok : checkTreeNode 12 85 12 [1,2,0,8,10,7,0,6,0,5,4] [11] [] t121047 = true := by
  decide +kernel
def t121046 : CertTree := (.conflictDup 1 4 8 11)
theorem t121046_ok : checkTreeNode 12 85 12 [1,2,10,8,0,7,0,6,11,5,4] [] [] t121046 = true := by
  decide +kernel
def t121045 : CertTree := (.conflictDup 2 4 5 7)
theorem t121045_ok : checkTreeNode 12 85 12 [1,2,10,8,0,7,11,6,0,5,4] [] [] t121045 = true := by
  decide +kernel
def t121044 : CertTree := (.conflictDup 2 4 4 6)
theorem t121044_ok : checkTreeNode 12 85 12 [1,2,10,8,11,7,0,6,0,5,4] [] [] t121044 = true := by
  decide +kernel
def t121043 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t121043_ok : checkTreeNode 12 85 12 [1,2,10,8,0,7,0,6,0,5,4] [11] [] t121043 = true := by
  decide +kernel
def t121042 : CertTree := (.conflictDup 5 7 8 11)
theorem t121042_ok : checkTreeNode 12 85 12 [1,2,0,0,7,11,8,6,10,5,4] [] [] t121042 = true := by
  decide +kernel
def t121041 : CertTree := (.branch false t159692 [(2,t159693),(5,t159694)])
theorem t121041_ok : checkTreeNode 12 85 12 [1,2,0,11,7,0,8,6,10,5,4] [] [] t121041 = true := by
  dsimp only [t121041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159692_ok,t159693_ok,t159694_ok]
  decide +kernel
def t121040 : CertTree := (.conflictDup 0 3 6 8)
theorem t121040_ok : checkTreeNode 12 85 12 [1,2,11,0,7,0,8,6,10,5,4] [] [] t121040 = true := by
  decide +kernel
def t121039 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t121039_ok : checkTreeNode 12 85 12 [1,2,0,0,7,0,8,6,10,5,4] [11] [] t121039 = true := by
  decide +kernel
def t121038 : CertTree := (.conflictDup 4 6 7 9)
theorem t121038_ok : checkTreeNode 12 85 12 [1,2,0,0,7,10,8,6,11,5,4] [] [] t121038 = true := by
  decide +kernel
def t121037 : CertTree := (.conflictDup 3 5 5 7)
theorem t121037_ok : checkTreeNode 12 85 12 [1,2,0,11,7,10,8,6,0,5,4] [] [] t121037 = true := by
  decide +kernel
def t121036 : CertTree := (.conflictDup 0 3 6 8)
theorem t121036_ok : checkTreeNode 12 85 12 [1,2,11,0,7,10,8,6,0,5,4] [] [] t121036 = true := by
  decide +kernel
def t121035 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t121035_ok : checkTreeNode 12 85 12 [1,2,0,0,7,10,8,6,0,5,4] [11] [] t121035 = true := by
  decide +kernel
def t121034 : CertTree := (.conflictDup 3 5 7 9)
theorem t121034_ok : checkTreeNode 12 85 12 [1,2,0,10,7,0,8,6,11,5,4] [] [] t121034 = true := by
  decide +kernel
def t121033 : CertTree := (.branch false t159689 [(2,t159690),(8,t159691)])
theorem t121033_ok : checkTreeNode 12 85 12 [1,2,0,10,7,11,8,6,0,5,4] [] [] t121033 = true := by
  dsimp only [t121033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159689_ok,t159690_ok,t159691_ok]
  decide +kernel
def t121032 : CertTree := (.conflictDup 0 3 6 8)
theorem t121032_ok : checkTreeNode 12 85 12 [1,2,11,10,7,0,8,6,0,5,4] [] [] t121032 = true := by
  decide +kernel
def t121031 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t121031_ok : checkTreeNode 12 85 12 [1,2,0,10,7,0,8,6,0,5,4] [11] [] t121031 = true := by
  decide +kernel
def t121030 : CertTree := (.conflictDup 6 8 8 10)
theorem t121030_ok : checkTreeNode 12 85 12 [1,2,0,0,7,8,10,6,11,5,4] [] [] t121030 = true := by
  decide +kernel
def t121029 : CertTree := (.conflictDup 3 5 5 7)
theorem t121029_ok : checkTreeNode 12 85 12 [1,2,0,11,7,8,10,6,0,5,4] [] [] t121029 = true := by
  decide +kernel
def t121028 : CertTree := (.branch false t159686 [(3,t159687),(8,t159688)])
theorem t121028_ok : checkTreeNode 12 85 12 [1,2,11,0,7,8,10,6,0,5,4] [] [] t121028 = true := by
  dsimp only [t121028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159686_ok,t159687_ok,t159688_ok]
  decide +kernel
def t121027 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t121027_ok : checkTreeNode 12 85 12 [1,2,0,0,7,8,10,6,0,5,4] [11] [] t121027 = true := by
  decide +kernel
def t121026 : CertTree := (.conflictDup 3 5 7 9)
theorem t121026_ok : checkTreeNode 12 85 12 [1,2,0,10,7,8,0,6,11,5,4] [] [] t121026 = true := by
  decide +kernel
def t121025 : CertTree := (.conflictDup 3 5 6 8)
theorem t121025_ok : checkTreeNode 12 85 12 [1,2,0,10,7,8,11,6,0,5,4] [] [] t121025 = true := by
  decide +kernel
def t121024 : CertTree := (.branch false t159683 [(6,t159684),(8,t159685)])
theorem t121024_ok : checkTreeNode 12 85 12 [1,2,11,10,7,8,0,6,0,5,4] [] [] t121024 = true := by
  dsimp only [t121024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159683_ok,t159684_ok,t159685_ok]
  decide +kernel
def t121023 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t121023_ok : checkTreeNode 12 85 12 [1,2,0,10,7,8,0,6,0,5,4] [11] [] t121023 = true := by
  decide +kernel
def t121022 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t121022_ok : checkTreeNode 12 85 12 [1,2,10,0,7,8,0,6,11,5,4] [] [] t121022 = true := by
  decide +kernel
def t121021 : CertTree := (.advance 1 3 t159682)
theorem t121021_ok : checkTreeNode 12 85 12 [1,2,10,0,7,8,11,6,0,5,4] [] [] t121021 = true := by
  dsimp only [t121021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159682_ok]
  decide +kernel
def t121020 : CertTree := (.advance 1 3 t159681)
theorem t121020_ok : checkTreeNode 12 85 12 [1,2,10,11,7,8,0,6,0,5,4] [] [] t121020 = true := by
  dsimp only [t121020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159681_ok]
  decide +kernel
def t121019 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t121019_ok : checkTreeNode 12 85 12 [1,2,10,0,7,8,0,6,0,5,4] [11] [] t121019 = true := by
  decide +kernel
def t121018 : CertTree := (.conflictDup 6 8 8 10)
theorem t121018_ok : checkTreeNode 12 85 12 [1,2,0,8,7,0,10,6,11,5,4] [] [] t121018 = true := by
  decide +kernel
def t121017 : CertTree := (.branch false t159678 [(2,t159679),(8,t159680)])
theorem t121017_ok : checkTreeNode 12 85 12 [1,2,0,8,7,11,10,6,0,5,4] [] [] t121017 = true := by
  dsimp only [t121017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159678_ok,t159679_ok,t159680_ok]
  decide +kernel
def t121016 : CertTree := (.dual 10002 [(833,p 0x5cb4a04a4e4473143188),(834,p 0x2e52504473143188)] [])
theorem t121016_ok : checkTreeNode 12 85 12 [1,2,11,8,7,0,10,6,0,5,4] [] [] t121016 = true := by
  decide +kernel
def t121015 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t121015_ok : checkTreeNode 12 85 12 [1,2,0,8,7,0,10,6,0,5,4] [11] [] t121015 = true := by
  decide +kernel
def t121014 : CertTree := (.conflictDup 4 6 7 9)
theorem t121014_ok : checkTreeNode 12 85 12 [1,2,0,8,7,10,0,6,11,5,4] [] [] t121014 = true := by
  decide +kernel
def t121013 : CertTree := (.conflictDup 4 6 6 8)
theorem t121013_ok : checkTreeNode 12 85 12 [1,2,0,8,7,10,11,6,0,5,4] [] [] t121013 = true := by
  decide +kernel
def t121012 : CertTree := (.dual 13 [(1,p 0x5cb4a0990730839439c8),(1,p 0x2e5a5044839839ca)] [])
theorem t121012_ok : checkTreeNode 12 85 12 [1,2,11,8,7,10,0,6,0,5,4] [] [] t121012 = true := by
  decide +kernel
def t121011 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t121011_ok : checkTreeNode 12 85 12 [1,2,0,8,7,10,0,6,0,5,4] [11] [] t121011 = true := by
  decide +kernel
def t85654 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t85654_ok : checkTreeNode 12 85 11 [1,4,7,0,2,0,0,8,10,6,3] [] [] t85654 = true := by
  decide +kernel
def t85653 : CertTree := (.advance 1 3 t122636)
theorem t85653_ok : checkTreeNode 12 85 11 [1,4,7,0,2,0,10,8,0,6,3] [] [] t85653 = true := by
  dsimp only [t85653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122636_ok]
  decide +kernel
def t85652 : CertTree := (.conflictDup 0 3 4 6)
theorem t85652_ok : checkTreeNode 12 85 11 [1,4,7,0,2,10,0,8,0,6,3] [] [] t85652 = true := by
  decide +kernel
def t85651 : CertTree := (.conflictDup 0 3 3 5)
theorem t85651_ok : checkTreeNode 12 85 11 [1,4,7,10,2,0,0,8,0,6,3] [] [] t85651 = true := by
  decide +kernel
def t85650 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t85650_ok : checkTreeNode 12 85 11 [1,4,7,0,2,0,0,8,0,6,3] [10] [] t85650 = true := by
  decide +kernel
def t85649 : CertTree := (.advance 1 3 t122635)
theorem t85649_ok : checkTreeNode 12 85 11 [1,4,7,0,2,0,8,0,10,6,3] [] [] t85649 = true := by
  dsimp only [t85649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122635_ok]
  decide +kernel
def t85648 : CertTree := (.advance 1 3 t122634)
theorem t85648_ok : checkTreeNode 12 85 11 [1,4,7,0,2,0,8,10,0,6,3] [] [] t85648 = true := by
  dsimp only [t85648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122634_ok]
  decide +kernel
def t85647 : CertTree := (.conflictDup 0 3 4 6)
theorem t85647_ok : checkTreeNode 12 85 11 [1,4,7,0,2,10,8,0,0,6,3] [] [] t85647 = true := by
  decide +kernel
def t85646 : CertTree := (.conflictDup 0 3 3 5)
theorem t85646_ok : checkTreeNode 12 85 11 [1,4,7,10,2,0,8,0,0,6,3] [] [] t85646 = true := by
  decide +kernel
def t85645 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85645_ok : checkTreeNode 12 85 11 [1,4,7,0,2,0,8,0,0,6,3] [10] [] t85645 = true := by
  decide +kernel
def t83775 : CertTree := (.conflictDup 5 7 8 10)
theorem t83775_ok : checkTreeNode 12 85 11 [1,2,0,0,0,8,7,6,10,5,4] [] [] t83775 = true := by
  decide +kernel
def t83774 : CertTree := (.branch false t121103 [(2,t121104),(3,t121105),(8,t121106)])
theorem t83774_ok : checkTreeNode 12 85 11 [1,2,0,0,10,8,7,6,0,5,4] [] [] t83774 = true := by
  dsimp only [t83774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121103_ok,t121104_ok,t121105_ok,t121106_ok]
  decide +kernel
def t83773 : CertTree := (.branch false t121099 [(2,t121100),(4,t121101),(8,t121102)])
theorem t83773_ok : checkTreeNode 12 85 11 [1,2,0,10,0,8,7,6,0,5,4] [] [] t83773 = true := by
  dsimp only [t83773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121099_ok,t121100_ok,t121101_ok,t121102_ok]
  decide +kernel
def t83772 : CertTree := (.conflictDup 0 3 6 8)
theorem t83772_ok : checkTreeNode 12 85 11 [1,2,10,0,0,8,7,6,0,5,4] [] [] t83772 = true := by
  decide +kernel
def t83771 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t83771_ok : checkTreeNode 12 85 11 [1,2,0,0,0,8,7,6,0,5,4] [10] [] t83771 = true := by
  decide +kernel
def t83770 : CertTree := (.branch false t121095 [(2,t121096),(3,t121097),(5,t121098)])
theorem t83770_ok : checkTreeNode 12 85 11 [1,2,0,0,8,0,7,6,10,5,4] [] [] t83770 = true := by
  dsimp only [t83770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121095_ok,t121096_ok,t121097_ok,t121098_ok]
  decide +kernel
def t83769 : CertTree := (.branch false t121091 [(2,t121092),(3,t121093),(8,t121094)])
theorem t83769_ok : checkTreeNode 12 85 11 [1,2,0,0,8,10,7,6,0,5,4] [] [] t83769 = true := by
  dsimp only [t83769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121091_ok,t121092_ok,t121093_ok,t121094_ok]
  decide +kernel
def t83768 : CertTree := (.branch false t121087 [(2,t121088),(5,t121089),(8,t121090)])
theorem t83768_ok : checkTreeNode 12 85 11 [1,2,0,10,8,0,7,6,0,5,4] [] [] t83768 = true := by
  dsimp only [t83768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121087_ok,t121088_ok,t121089_ok,t121090_ok]
  decide +kernel
def t83767 : CertTree := (.conflictDup 0 3 6 8)
theorem t83767_ok : checkTreeNode 12 85 11 [1,2,10,0,8,0,7,6,0,5,4] [] [] t83767 = true := by
  decide +kernel
def t83766 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t83766_ok : checkTreeNode 12 85 11 [1,2,0,0,8,0,7,6,0,5,4] [10] [] t83766 = true := by
  decide +kernel
def t83765 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t83765_ok : checkTreeNode 12 85 11 [1,2,0,8,0,0,7,6,10,5,4] [] [] t83765 = true := by
  decide +kernel
def t83764 : CertTree := (.branch false t121083 [(2,t121084),(4,t121085),(8,t121086)])
theorem t83764_ok : checkTreeNode 12 85 11 [1,2,0,8,0,10,7,6,0,5,4] [] [] t83764 = true := by
  dsimp only [t83764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121083_ok,t121084_ok,t121085_ok,t121086_ok]
  decide +kernel
def t83763 : CertTree := (.branch false t121079 [(2,t121080),(5,t121081),(8,t121082)])
theorem t83763_ok : checkTreeNode 12 85 11 [1,2,0,8,10,0,7,6,0,5,4] [] [] t83763 = true := by
  dsimp only [t83763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121079_ok,t121080_ok,t121081_ok,t121082_ok]
  decide +kernel
def t83762 : CertTree := (.conflictDup 0 3 6 8)
theorem t83762_ok : checkTreeNode 12 85 11 [1,2,10,8,0,0,7,6,0,5,4] [] [] t83762 = true := by
  decide +kernel
def t83761 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t83761_ok : checkTreeNode 12 85 11 [1,2,0,8,0,0,7,6,0,5,4] [10] [] t83761 = true := by
  decide +kernel
def t83760 : CertTree := (.conflictDup 5 7 8 10)
theorem t83760_ok : checkTreeNode 12 85 11 [1,2,0,0,0,7,8,6,10,5,4] [] [] t83760 = true := by
  decide +kernel
def t83759 : CertTree := (.branch false t121075 [(2,t121076),(3,t121077),(8,t121078)])
theorem t83759_ok : checkTreeNode 12 85 11 [1,2,0,0,10,7,8,6,0,5,4] [] [] t83759 = true := by
  dsimp only [t83759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121075_ok,t121076_ok,t121077_ok,t121078_ok]
  decide +kernel
def t83758 : CertTree := (.branch false t121071 [(2,t121072),(4,t121073),(8,t121074)])
theorem t83758_ok : checkTreeNode 12 85 11 [1,2,0,10,0,7,8,6,0,5,4] [] [] t83758 = true := by
  dsimp only [t83758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121071_ok,t121072_ok,t121073_ok,t121074_ok]
  decide +kernel
def t83757 : CertTree := (.dual 10000 [(3333,p 0x29291a2108),(3334,p 0x2529162108),(3333,p 0x2108)] [])
theorem t83757_ok : checkTreeNode 12 85 11 [1,2,10,0,0,7,8,6,0,5,4] [] [] t83757 = true := by
  decide +kernel
def t83756 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t83756_ok : checkTreeNode 12 85 11 [1,2,0,0,0,7,8,6,0,5,4] [10] [] t83756 = true := by
  decide +kernel
def t83755 : CertTree := (.conflictDup 4 6 8 10)
theorem t83755_ok : checkTreeNode 12 85 11 [1,2,0,0,8,7,0,6,10,5,4] [] [] t83755 = true := by
  decide +kernel
def t83754 : CertTree := (.branch false t121067 [(2,t121068),(3,t121069),(8,t121070)])
theorem t83754_ok : checkTreeNode 12 85 11 [1,2,0,0,8,7,10,6,0,5,4] [] [] t83754 = true := by
  dsimp only [t83754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121067_ok,t121068_ok,t121069_ok,t121070_ok]
  decide +kernel
def t83753 : CertTree := (.branch false t121063 [(2,t121064),(6,t121065),(8,t121066)])
theorem t83753_ok : checkTreeNode 12 85 11 [1,2,0,10,8,7,0,6,0,5,4] [] [] t83753 = true := by
  dsimp only [t83753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121063_ok,t121064_ok,t121065_ok,t121066_ok]
  decide +kernel
def t83752 : CertTree := (.branch false t121059 [(3,t121060),(6,t121061),(8,t121062)])
theorem t83752_ok : checkTreeNode 12 85 11 [1,2,10,0,8,7,0,6,0,5,4] [] [] t83752 = true := by
  dsimp only [t83752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121059_ok,t121060_ok,t121061_ok,t121062_ok]
  decide +kernel
def t83751 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t83751_ok : checkTreeNode 12 85 11 [1,2,0,0,8,7,0,6,0,5,4] [10] [] t83751 = true := by
  decide +kernel
def t83750 : CertTree := (.branch false t121055 [(2,t121056),(4,t121057),(6,t121058)])
theorem t83750_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,0,6,10,5,4] [] [] t83750 = true := by
  dsimp only [t83750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121055_ok,t121056_ok,t121057_ok,t121058_ok]
  decide +kernel
def t83749 : CertTree := (.branch false t121051 [(2,t121052),(4,t121053),(8,t121054)])
theorem t83749_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,10,6,0,5,4] [] [] t83749 = true := by
  dsimp only [t83749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121051_ok,t121052_ok,t121053_ok,t121054_ok]
  decide +kernel
def t83748 : CertTree := (.branch false t121047 [(2,t121048),(6,t121049),(8,t121050)])
theorem t83748_ok : checkTreeNode 12 85 11 [1,2,0,8,10,7,0,6,0,5,4] [] [] t83748 = true := by
  dsimp only [t83748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121047_ok,t121048_ok,t121049_ok,t121050_ok]
  decide +kernel
def t83747 : CertTree := (.branch false t121043 [(4,t121044),(6,t121045),(8,t121046)])
theorem t83747_ok : checkTreeNode 12 85 11 [1,2,10,8,0,7,0,6,0,5,4] [] [] t83747 = true := by
  dsimp only [t83747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121043_ok,t121044_ok,t121045_ok,t121046_ok]
  decide +kernel
def t83746 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83746_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,0,6,0,5,4] [10] [] t83746 = true := by
  decide +kernel
def t83745 : CertTree := (.branch false t121039 [(2,t121040),(3,t121041),(5,t121042)])
theorem t83745_ok : checkTreeNode 12 85 11 [1,2,0,0,7,0,8,6,10,5,4] [] [] t83745 = true := by
  dsimp only [t83745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121039_ok,t121040_ok,t121041_ok,t121042_ok]
  decide +kernel
def t83744 : CertTree := (.branch false t121035 [(2,t121036),(3,t121037),(8,t121038)])
theorem t83744_ok : checkTreeNode 12 85 11 [1,2,0,0,7,10,8,6,0,5,4] [] [] t83744 = true := by
  dsimp only [t83744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121035_ok,t121036_ok,t121037_ok,t121038_ok]
  decide +kernel
def t83743 : CertTree := (.branch false t121031 [(2,t121032),(5,t121033),(8,t121034)])
theorem t83743_ok : checkTreeNode 12 85 11 [1,2,0,10,7,0,8,6,0,5,4] [] [] t83743 = true := by
  dsimp only [t83743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121031_ok,t121032_ok,t121033_ok,t121034_ok]
  decide +kernel
def t83742 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t83742_ok : checkTreeNode 12 85 11 [1,2,10,0,7,0,8,6,0,5,4] [] [] t83742 = true := by
  decide +kernel
def t83741 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t83741_ok : checkTreeNode 12 85 11 [1,2,0,0,7,0,8,6,0,5,4] [10] [] t83741 = true := by
  decide +kernel
def t83740 : CertTree := (.conflictDup 4 6 8 10)
theorem t83740_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,0,6,10,5,4] [] [] t83740 = true := by
  decide +kernel
def t83739 : CertTree := (.branch false t121027 [(2,t121028),(3,t121029),(8,t121030)])
theorem t83739_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,10,6,0,5,4] [] [] t83739 = true := by
  dsimp only [t83739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121027_ok,t121028_ok,t121029_ok,t121030_ok]
  decide +kernel
def t83738 : CertTree := (.branch false t121023 [(2,t121024),(6,t121025),(8,t121026)])
theorem t83738_ok : checkTreeNode 12 85 11 [1,2,0,10,7,8,0,6,0,5,4] [] [] t83738 = true := by
  dsimp only [t83738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121023_ok,t121024_ok,t121025_ok,t121026_ok]
  decide +kernel
def t83737 : CertTree := (.branch false t121019 [(3,t121020),(6,t121021),(8,t121022)])
theorem t83737_ok : checkTreeNode 12 85 11 [1,2,10,0,7,8,0,6,0,5,4] [] [] t83737 = true := by
  dsimp only [t83737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121019_ok,t121020_ok,t121021_ok,t121022_ok]
  decide +kernel
def t83736 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t83736_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,0,6,0,5,4] [10] [] t83736 = true := by
  decide +kernel
def t83735 : CertTree := (.conflictDup 3 5 8 10)
theorem t83735_ok : checkTreeNode 12 85 11 [1,2,0,8,7,0,0,6,10,5,4] [] [] t83735 = true := by
  decide +kernel
def t83734 : CertTree := (.branch false t121015 [(2,t121016),(5,t121017),(8,t121018)])
theorem t83734_ok : checkTreeNode 12 85 11 [1,2,0,8,7,0,10,6,0,5,4] [] [] t83734 = true := by
  dsimp only [t83734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121015_ok,t121016_ok,t121017_ok,t121018_ok]
  decide +kernel
def t83733 : CertTree := (.branch false t121011 [(2,t121012),(6,t121013),(8,t121014)])
theorem t83733_ok : checkTreeNode 12 85 11 [1,2,0,8,7,10,0,6,0,5,4] [] [] t83733 = true := by
  dsimp only [t83733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121011_ok,t121012_ok,t121013_ok,t121014_ok]
  decide +kernel
def t83732 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t83732_ok : checkTreeNode 12 85 11 [1,2,10,8,7,0,0,6,0,5,4] [] [] t83732 = true := by
  decide +kernel
def t83731 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t83731_ok : checkTreeNode 12 85 11 [1,2,0,8,7,0,0,6,0,5,4] [10] [] t83731 = true := by
  decide +kernel
def t49743 : CertTree := (.branch false t85650 [(3,t85651),(5,t85652),(6,t85653),(8,t85654)])
theorem t49743_ok : checkTreeNode 12 85 10 [1,4,7,0,2,0,0,8,0,6,3] [] [] t49743 = true := by
  dsimp only [t49743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85650_ok,t85651_ok,t85652_ok,t85653_ok,t85654_ok]
  decide +kernel
def t49742 : CertTree := (.branch false t85645 [(3,t85646),(5,t85647),(7,t85648),(8,t85649)])
theorem t49742_ok : checkTreeNode 12 85 10 [1,4,7,0,2,0,8,0,0,6,3] [] [] t49742 = true := by
  dsimp only [t49742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85645_ok,t85646_ok,t85647_ok,t85648_ok,t85649_ok]
  decide +kernel
def t47736 : CertTree := (.branch false t83771 [(2,t83772),(3,t83773),(4,t83774),(8,t83775)])
theorem t47736_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,7,6,0,5,4] [] [] t47736 = true := by
  dsimp only [t47736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83771_ok,t83772_ok,t83773_ok,t83774_ok,t83775_ok]
  decide +kernel
def t47735 : CertTree := (.branch false t83766 [(2,t83767),(3,t83768),(5,t83769),(8,t83770)])
theorem t47735_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,7,6,0,5,4] [] [] t47735 = true := by
  dsimp only [t47735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83766_ok,t83767_ok,t83768_ok,t83769_ok,t83770_ok]
  decide +kernel
def t47734 : CertTree := (.branch false t83761 [(2,t83762),(4,t83763),(5,t83764),(8,t83765)])
theorem t47734_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,7,6,0,5,4] [] [] t47734 = true := by
  dsimp only [t47734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83761_ok,t83762_ok,t83763_ok,t83764_ok,t83765_ok]
  decide +kernel
def t47733 : CertTree := (.branch false t83756 [(2,t83757),(3,t83758),(4,t83759),(8,t83760)])
theorem t47733_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,8,6,0,5,4] [] [] t47733 = true := by
  dsimp only [t47733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83756_ok,t83757_ok,t83758_ok,t83759_ok,t83760_ok]
  decide +kernel
def t47732 : CertTree := (.branch false t83751 [(2,t83752),(3,t83753),(6,t83754),(8,t83755)])
theorem t47732_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,0,6,0,5,4] [] [] t47732 = true := by
  dsimp only [t47732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83751_ok,t83752_ok,t83753_ok,t83754_ok,t83755_ok]
  decide +kernel
def t47731 : CertTree := (.branch false t83746 [(2,t83747),(4,t83748),(6,t83749),(8,t83750)])
theorem t47731_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,0,6,0,5,4] [] [] t47731 = true := by
  dsimp only [t47731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83746_ok,t83747_ok,t83748_ok,t83749_ok,t83750_ok]
  decide +kernel
def t47730 : CertTree := (.branch false t83741 [(2,t83742),(3,t83743),(5,t83744),(8,t83745)])
theorem t47730_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,8,6,0,5,4] [] [] t47730 = true := by
  dsimp only [t47730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83741_ok,t83742_ok,t83743_ok,t83744_ok,t83745_ok]
  decide +kernel
def t47729 : CertTree := (.branch false t83736 [(2,t83737),(3,t83738),(6,t83739),(8,t83740)])
theorem t47729_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,0,6,0,5,4] [] [] t47729 = true := by
  dsimp only [t47729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83736_ok,t83737_ok,t83738_ok,t83739_ok,t83740_ok]
  decide +kernel
def t47728 : CertTree := (.branch false t83731 [(2,t83732),(5,t83733),(6,t83734),(8,t83735)])
theorem t47728_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,0,6,0,5,4] [] [] t47728 = true := by
  dsimp only [t47728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83731_ok,t83732_ok,t83733_ok,t83734_ok,t83735_ok]
  decide +kernel
def t25727 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t25727_ok : checkTreeNode 12 85 9 [1,4,7,0,2,0,0,0,8,6,3] [] [] t25727 = true := by
  decide +kernel
def t25726 : CertTree := (.advance 9 11 t49743)
theorem t25726_ok : checkTreeNode 12 85 9 [1,4,7,0,2,0,0,8,0,6,3] [] [] t25726 = true := by
  dsimp only [t25726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49743_ok]
  decide +kernel
def t25725 : CertTree := (.advance 9 11 t49742)
theorem t25725_ok : checkTreeNode 12 85 9 [1,4,7,0,2,0,8,0,0,6,3] [] [] t25725 = true := by
  dsimp only [t25725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49742_ok]
  decide +kernel
def t25724 : CertTree := (.dual 1 [(1,p 0x1344739c2108)] [])
theorem t25724_ok : checkTreeNode 12 85 9 [1,4,7,0,2,8,0,0,0,6,3] [] [] t25724 = true := by
  decide +kernel
def t25723 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t25723_ok : checkTreeNode 12 85 9 [1,4,7,8,2,0,0,0,0,6,3] [] [] t25723 = true := by
  decide +kernel
def t25722 : CertTree := (.dual 48 [(2,p 0x175d74c831478c41852082902),(1,p 0x175d344731468a41842082102),(2,p 0x175d144731468841842082102),(3,p 0x174513c63142908),(1,p 0x113c63182108)] [])
theorem t25722_ok : checkTreeNode 12 85 9 [1,4,7,0,2,0,0,0,0,6,3] [8] [] t25722 = true := by
  decide +kernel
def t24320 : CertTree := (.conflictDup 6 8 8 10)
theorem t24320_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,7,6,8,5,4] [] [] t24320 = true := by
  decide +kernel
def t24319 : CertTree := (.advance 9 11 t47736)
theorem t24319_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,7,6,0,5,4] [] [] t24319 = true := by
  dsimp only [t24319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47736_ok]
  decide +kernel
def t24318 : CertTree := (.advance 9 11 t47735)
theorem t24318_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,7,6,0,5,4] [] [] t24318 = true := by
  dsimp only [t24318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47735_ok]
  decide +kernel
def t24317 : CertTree := (.advance 9 11 t47734)
theorem t24317_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,7,6,0,5,4] [] [] t24317 = true := by
  dsimp only [t24317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47734_ok]
  decide +kernel
def t24316 : CertTree := (.dual 4 [(1,p 0x5c94a06962108),(3,p 0x6962108)] [])
theorem t24316_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,7,6,0,5,4] [] [] t24316 = true := by
  decide +kernel
def t24315 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t24315_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,7,6,0,5,4] [8] [] t24315 = true := by
  decide +kernel
def t24314 : CertTree := (.dual 10000 [(3333,p 0x2239cc34b1c318818c2),(3334,p 0x2108)] [])
theorem t24314_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,6,8,5,4] [] [] t24314 = true := by
  decide +kernel
def t24313 : CertTree := (.advance 9 11 t47733)
theorem t24313_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,8,6,0,5,4] [] [] t24313 = true := by
  dsimp only [t24313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47733_ok]
  decide +kernel
def t24312 : CertTree := (.advance 9 11 t47732)
theorem t24312_ok : checkTreeNode 12 85 9 [1,2,0,0,8,7,0,6,0,5,4] [] [] t24312 = true := by
  dsimp only [t24312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47732_ok]
  decide +kernel
def t24311 : CertTree := (.advance 9 11 t47731)
theorem t24311_ok : checkTreeNode 12 85 9 [1,2,0,8,0,7,0,6,0,5,4] [] [] t24311 = true := by
  dsimp only [t24311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47731_ok]
  decide +kernel
def t24310 : CertTree := (.dual 1 [(1,p 0x4a521ce7162108)] [])
theorem t24310_ok : checkTreeNode 12 85 9 [1,2,8,0,0,7,0,6,0,5,4] [] [] t24310 = true := by
  decide +kernel
def t24309 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t24309_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,6,0,5,4] [8] [] t24309 = true := by
  decide +kernel
def t24308 : CertTree := (.dual 10000 [(3333,p 0x2278c628b1c318818c2),(3334,p 0x2108)] [])
theorem t24308_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,0,6,8,5,4] [] [] t24308 = true := by
  decide +kernel
def t24307 : CertTree := (.advance 9 11 t47730)
theorem t24307_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,8,6,0,5,4] [] [] t24307 = true := by
  dsimp only [t24307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47730_ok]
  decide +kernel
def t24306 : CertTree := (.advance 9 11 t47729)
theorem t24306_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,0,6,0,5,4] [] [] t24306 = true := by
  dsimp only [t24306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47729_ok]
  decide +kernel
def t24305 : CertTree := (.advance 9 11 t47728)
theorem t24305_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,0,6,0,5,4] [] [] t24305 = true := by
  dsimp only [t24305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47728_ok]
  decide +kernel
def t24304 : CertTree := (.dual 10000 [(1111,p 0xb94941134631458a41842082102),(3333,p 0x4a523c63182108),(1112,p 0x25291e318c),(3333,p 0x1e318c)] [])
theorem t24304_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,0,6,0,5,4] [] [] t24304 = true := by
  decide +kernel
def t24303 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t24303_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,0,6,0,5,4] [8] [] t24303 = true := by
  decide +kernel
def t12626 : CertTree := (.conflictDup 4 6 9 11)
theorem t12626_ok : checkTreeNode 12 85 8 [1,4,0,0,2,7,0,0,0,6,3] [] [] t12626 = true := by
  decide +kernel
def t12625 : CertTree := (.conflictDup 3 5 9 11)
theorem t12625_ok : checkTreeNode 12 85 8 [1,4,0,7,2,0,0,0,0,6,3] [] [] t12625 = true := by
  decide +kernel
def t12624 : CertTree := (.branch false t25722 [(3,t25723),(5,t25724),(6,t25725),(7,t25726),(8,t25727)])
theorem t12624_ok : checkTreeNode 12 85 8 [1,4,7,0,2,0,0,0,0,6,3] [] [] t12624 = true := by
  dsimp only [t12624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25722_ok,t25723_ok,t25724_ok,t25725_ok,t25726_ok,t25727_ok]
  decide +kernel
def t12623 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t12623_ok : checkTreeNode 12 85 8 [1,4,0,0,2,0,0,0,0,6,3] [7] [] t12623 = true := by
  decide +kernel
def t11497 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t11497_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,6,7,5,4] [] [] t11497 = true := by
  decide +kernel
def t11496 : CertTree := (.branch false t24315 [(2,t24316),(3,t24317),(4,t24318),(5,t24319),(8,t24320)])
theorem t11496_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,7,6,0,5,4] [] [] t11496 = true := by
  dsimp only [t11496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24315_ok,t24316_ok,t24317_ok,t24318_ok,t24319_ok,t24320_ok]
  decide +kernel
def t11495 : CertTree := (.branch false t24309 [(2,t24310),(3,t24311),(4,t24312),(6,t24313),(8,t24314)])
theorem t11495_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,0,6,0,5,4] [] [] t11495 = true := by
  dsimp only [t11495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24309_ok,t24310_ok,t24311_ok,t24312_ok,t24313_ok,t24314_ok]
  decide +kernel
def t11494 : CertTree := (.branch false t24303 [(2,t24304),(3,t24305),(5,t24306),(6,t24307),(8,t24308)])
theorem t11494_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,0,6,0,5,4] [] [] t11494 = true := by
  dsimp only [t11494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24303_ok,t24304_ok,t24305_ok,t24306_ok,t24307_ok,t24308_ok]
  decide +kernel
end Pure12L85
