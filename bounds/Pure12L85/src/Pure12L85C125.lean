import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207949 : CertTree := (.conflictDup 1 5 7 11)
theorem t207949_ok : checkTreeNode 12 85 15 [3,6,12,10,1,0,4,14,8,5,2] [] [] t207949 = true := by
  decide +kernel
def t207948 : CertTree := (.conflictDup 4 6 8 11)
theorem t207948_ok : checkTreeNode 12 85 15 [3,6,12,10,1,14,4,0,8,5,2] [] [] t207948 = true := by
  decide +kernel
def t207947 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t207947_ok : checkTreeNode 12 85 15 [3,6,12,10,1,0,4,0,8,5,2] [14] [] t207947 = true := by
  decide +kernel
def t201308 : CertTree := (.branch false t207947 [(5,t207948),(7,t207949)])
theorem t201308_ok : checkTreeNode 12 85 14 [3,6,12,10,1,0,4,0,8,5,2] [] [] t201308 = true := by
  dsimp only [t201308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207947_ok,t207948_ok,t207949_ok]
  decide +kernel
def t201307 : CertTree := (.conflictDup 5 7 8 10)
theorem t201307_ok : checkTreeNode 12 85 14 [3,5,6,0,1,13,4,12,10,7,2] [] [] t201307 = true := by
  decide +kernel
def t201306 : CertTree := (.conflictDup 2 4 8 11)
theorem t201306_ok : checkTreeNode 12 85 14 [3,5,6,13,1,0,4,12,10,7,2] [] [] t201306 = true := by
  decide +kernel
def t201305 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t201305_ok : checkTreeNode 12 85 14 [3,5,6,0,1,0,4,12,10,7,2] [13] [] t201305 = true := by
  decide +kernel
def t201304 : CertTree := (.conflictDup 4 7 8 10)
theorem t201304_ok : checkTreeNode 12 85 14 [3,7,9,0,1,4,13,11,12,6,2] [] [] t201304 = true := by
  decide +kernel
def t201303 : CertTree := (.conflictDup 3 6 8 10)
theorem t201303_ok : checkTreeNode 12 85 14 [3,7,9,13,1,4,0,11,12,6,2] [] [] t201303 = true := by
  decide +kernel
def t201302 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t201302_ok : checkTreeNode 12 85 14 [3,7,9,0,1,4,0,11,12,6,2] [13] [] t201302 = true := by
  decide +kernel
def t185931 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t185931_ok : checkTreeNode 12 85 13 [3,6,0,10,1,0,4,12,8,5,2] [] [] t185931 = true := by
  decide +kernel
def t185930 : CertTree := (.conflictDup 4 6 8 10)
theorem t185930_ok : checkTreeNode 12 85 13 [3,6,0,10,1,12,4,0,8,5,2] [] [] t185930 = true := by
  decide +kernel
def t185929 : CertTree := (.advance 8 10 t201308)
theorem t185929_ok : checkTreeNode 12 85 13 [3,6,12,10,1,0,4,0,8,5,2] [] [] t185929 = true := by
  dsimp only [t185929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201308_ok]
  decide +kernel
def t185928 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t185928_ok : checkTreeNode 12 85 13 [3,6,0,10,1,0,4,0,8,5,2] [12] [] t185928 = true := by
  decide +kernel
def t185927 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t185927_ok : checkTreeNode 12 85 13 [3,5,0,10,1,0,4,12,6,7,2] [] [] t185927 = true := by
  decide +kernel
def t185926 : CertTree := (.conflictDup 4 6 8 10)
theorem t185926_ok : checkTreeNode 12 85 13 [3,5,0,10,1,12,4,0,6,7,2] [] [] t185926 = true := by
  decide +kernel
def t185925 : CertTree := (.dual 10 [(1,p 0x2e520e3c73143988),(1,p 0x1321071e398a)] [])
theorem t185925_ok : checkTreeNode 12 85 13 [3,5,12,10,1,0,4,0,6,7,2] [] [] t185925 = true := by
  decide +kernel
def t185924 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t185924_ok : checkTreeNode 12 85 13 [3,5,0,10,1,0,4,0,6,7,2] [12] [] t185924 = true := by
  decide +kernel
def t185923 : CertTree := (.branch false t201305 [(3,t201306),(5,t201307)])
theorem t185923_ok : checkTreeNode 12 85 13 [3,5,6,0,1,0,4,12,10,7,2] [] [] t185923 = true := by
  dsimp only [t185923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201305_ok,t201306_ok,t201307_ok]
  decide +kernel
def t185922 : CertTree := (.conflictDup 4 7 8 10)
theorem t185922_ok : checkTreeNode 12 85 13 [3,5,6,0,1,12,4,0,10,7,2] [] [] t185922 = true := by
  decide +kernel
def t185921 : CertTree := (.conflictDup 2 5 8 11)
theorem t185921_ok : checkTreeNode 12 85 13 [3,5,6,12,1,0,4,0,10,7,2] [] [] t185921 = true := by
  decide +kernel
def t185920 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t185920_ok : checkTreeNode 12 85 13 [3,5,6,0,1,0,4,0,10,7,2] [12] [] t185920 = true := by
  decide +kernel
def t185919 : CertTree := (.branch false t201302 [(3,t201303),(6,t201304)])
theorem t185919_ok : checkTreeNode 12 85 13 [3,7,9,0,1,4,0,11,12,6,2] [] [] t185919 = true := by
  dsimp only [t185919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201302_ok,t201303_ok,t201304_ok]
  decide +kernel
def t185918 : CertTree := (.conflictDup 1 3 5 7)
theorem t185918_ok : checkTreeNode 12 85 13 [3,7,9,0,1,4,12,11,0,6,2] [] [] t185918 = true := by
  decide +kernel
def t185917 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t185917_ok : checkTreeNode 12 85 13 [3,7,9,12,1,4,0,11,0,6,2] [] [] t185917 = true := by
  decide +kernel
def t185916 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185916_ok : checkTreeNode 12 85 13 [3,7,9,0,1,4,0,11,0,6,2] [12] [] t185916 = true := by
  decide +kernel
def t157076 : CertTree := (.branch false t185928 [(2,t185929),(5,t185930),(7,t185931)])
theorem t157076_ok : checkTreeNode 12 85 12 [3,6,0,10,1,0,4,0,8,5,2] [] [] t157076 = true := by
  dsimp only [t157076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185928_ok,t185929_ok,t185930_ok,t185931_ok]
  decide +kernel
def t157075 : CertTree := (.conflictDup 6 8 8 11)
theorem t157075_ok : checkTreeNode 12 85 12 [3,6,10,0,1,0,4,11,8,5,2] [] [] t157075 = true := by
  decide +kernel
def t157074 : CertTree := (.conflictDup 5 7 8 11)
theorem t157074_ok : checkTreeNode 12 85 12 [3,6,10,0,1,11,4,0,8,5,2] [] [] t157074 = true := by
  decide +kernel
def t157073 : CertTree := (.dual 16 [(2,p 0x2e520e3c73143988),(1,p 0x1121071e398a)] [])
theorem t157073_ok : checkTreeNode 12 85 12 [3,6,10,11,1,0,4,0,8,5,2] [] [] t157073 = true := by
  decide +kernel
def t157072 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t157072_ok : checkTreeNode 12 85 12 [3,6,10,0,1,0,4,0,8,5,2] [11] [] t157072 = true := by
  decide +kernel
def t157071 : CertTree := (.conflictDup 1 3 8 10)
theorem t157071_ok : checkTreeNode 12 85 12 [3,6,10,0,1,0,4,8,11,5,2] [] [] t157071 = true := by
  decide +kernel
def t157070 : CertTree := (.conflictDup 4 6 6 8)
theorem t157070_ok : checkTreeNode 12 85 12 [3,6,10,0,1,11,4,8,0,5,2] [] [] t157070 = true := by
  decide +kernel
def t157069 : CertTree := (.conflictDup 3 5 6 8)
theorem t157069_ok : checkTreeNode 12 85 12 [3,6,10,11,1,0,4,8,0,5,2] [] [] t157069 = true := by
  decide +kernel
def t157068 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t157068_ok : checkTreeNode 12 85 12 [3,6,10,0,1,0,4,8,0,5,2] [11] [] t157068 = true := by
  decide +kernel
def t157067 : CertTree := (.dual 13 [(1,p 0x44831468a41852082902),(1,p 0x1120c5162906)] [])
theorem t157067_ok : checkTreeNode 12 85 12 [3,7,5,0,1,0,4,9,11,6,2] [] [] t157067 = true := by
  decide +kernel
def t157066 : CertTree := (.conflictDup 0 3 5 7)
theorem t157066_ok : checkTreeNode 12 85 12 [3,7,5,0,1,11,4,9,0,6,2] [] [] t157066 = true := by
  decide +kernel
def t157065 : CertTree := (.conflictDup 1 3 3 5)
theorem t157065_ok : checkTreeNode 12 85 12 [3,7,5,11,1,0,4,9,0,6,2] [] [] t157065 = true := by
  decide +kernel
def t157064 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t157064_ok : checkTreeNode 12 85 12 [3,7,5,0,1,0,4,9,0,6,2] [11] [] t157064 = true := by
  decide +kernel
def t157063 : CertTree := (.branch false t185924 [(2,t185925),(5,t185926),(7,t185927)])
theorem t157063_ok : checkTreeNode 12 85 12 [3,5,0,10,1,0,4,0,6,7,2] [] [] t157063 = true := by
  dsimp only [t157063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185924_ok,t185925_ok,t185926_ok,t185927_ok]
  decide +kernel
def t157062 : CertTree := (.branch false t185920 [(3,t185921),(5,t185922),(7,t185923)])
theorem t157062_ok : checkTreeNode 12 85 12 [3,5,6,0,1,0,4,0,10,7,2] [] [] t157062 = true := by
  dsimp only [t157062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185920_ok,t185921_ok,t185922_ok,t185923_ok]
  decide +kernel
def t157061 : CertTree := (.conflictDup 0 3 8 11)
theorem t157061_ok : checkTreeNode 12 85 12 [3,7,9,0,1,4,0,0,11,6,2] [] [] t157061 = true := by
  decide +kernel
def t157060 : CertTree := (.branch false t185916 [(3,t185917),(6,t185918),(8,t185919)])
theorem t157060_ok : checkTreeNode 12 85 12 [3,7,9,0,1,4,0,11,0,6,2] [] [] t157060 = true := by
  dsimp only [t157060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185916_ok,t185917_ok,t185918_ok,t185919_ok]
  decide +kernel
def t157059 : CertTree := (.conflictDup 1 3 4 7)
theorem t157059_ok : checkTreeNode 12 85 12 [3,7,9,0,1,4,11,0,0,6,2] [] [] t157059 = true := by
  decide +kernel
def t157058 : CertTree := (.conflictDup 1 3 3 6)
theorem t157058_ok : checkTreeNode 12 85 12 [3,7,9,11,1,4,0,0,0,6,2] [] [] t157058 = true := by
  decide +kernel
def t157057 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t157057_ok : checkTreeNode 12 85 12 [3,7,9,0,1,4,0,0,0,6,2] [11] [] t157057 = true := by
  decide +kernel
def t117121 : CertTree := (.conflictDup 0 3 8 11)
theorem t117121_ok : checkTreeNode 12 85 11 [3,8,6,0,1,0,4,9,10,5,2] [] [] t117121 = true := by
  decide +kernel
def t117120 : CertTree := (.conflictDup 1 3 5 7)
theorem t117120_ok : checkTreeNode 12 85 11 [3,8,6,0,1,10,4,9,0,5,2] [] [] t117120 = true := by
  decide +kernel
def t117119 : CertTree := (.conflictDup 0 2 3 5)
theorem t117119_ok : checkTreeNode 12 85 11 [3,8,6,10,1,0,4,9,0,5,2] [] [] t117119 = true := by
  decide +kernel
def t117118 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t117118_ok : checkTreeNode 12 85 11 [3,8,6,0,1,0,4,9,0,5,2] [10] [] t117118 = true := by
  decide +kernel
def t117117 : CertTree := (.dual 11 [(1,p 0x890628f2c518820c2),(1,p 0x78c628b1c318818c2)] [])
theorem t117117_ok : checkTreeNode 12 85 11 [3,6,0,0,1,0,4,10,8,5,2] [] [] t117117 = true := by
  decide +kernel
def t117116 : CertTree := (.conflictDup 4 7 8 11)
theorem t117116_ok : checkTreeNode 12 85 11 [3,6,0,0,1,10,4,0,8,5,2] [] [] t117116 = true := by
  decide +kernel
def t117115 : CertTree := (.advance 3 5 t157076)
theorem t117115_ok : checkTreeNode 12 85 11 [3,6,0,10,1,0,4,0,8,5,2] [] [] t117115 = true := by
  dsimp only [t117115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157076_ok]
  decide +kernel
def t117114 : CertTree := (.branch false t157072 [(3,t157073),(5,t157074),(7,t157075)])
theorem t117114_ok : checkTreeNode 12 85 11 [3,6,10,0,1,0,4,0,8,5,2] [] [] t117114 = true := by
  dsimp only [t117114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157072_ok,t157073_ok,t157074_ok,t157075_ok]
  decide +kernel
def t117113 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t117113_ok : checkTreeNode 12 85 11 [3,6,0,0,1,0,4,0,8,5,2] [10] [] t117113 = true := by
  decide +kernel
def t117112 : CertTree := (.dual 11 [(1,p 0x890628f2c518820c2),(1,p 0x78c628b1c318818c2)] [])
theorem t117112_ok : checkTreeNode 12 85 11 [3,6,0,0,1,0,4,8,10,5,2] [] [] t117112 = true := by
  decide +kernel
def t117111 : CertTree := (.dual 5000 [(345,p 0x5cb4a05a4e252612929134518828c2),(172,p 0x172d2812938d2c318818c2),(690,p 0x18c6)] [])
theorem t117111_ok : checkTreeNode 12 85 11 [3,6,0,0,1,10,4,8,0,5,2] [] [] t117111 = true := by
  decide +kernel
def t117110 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2),(1,p 0x318c)] [])
theorem t117110_ok : checkTreeNode 12 85 11 [3,6,0,10,1,0,4,8,0,5,2] [] [] t117110 = true := by
  decide +kernel
def t117109 : CertTree := (.branch false t157068 [(3,t157069),(5,t157070),(8,t157071)])
theorem t117109_ok : checkTreeNode 12 85 11 [3,6,10,0,1,0,4,8,0,5,2] [] [] t117109 = true := by
  dsimp only [t117109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157068_ok,t157069_ok,t157070_ok,t157071_ok]
  decide +kernel
def t117108 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t117108_ok : checkTreeNode 12 85 11 [3,6,0,0,1,0,4,8,0,5,2] [10] [] t117108 = true := by
  decide +kernel
def t117107 : CertTree := (.conflictDup 0 3 8 11)
theorem t117107_ok : checkTreeNode 12 85 11 [3,6,8,0,1,0,4,0,10,5,2] [] [] t117107 = true := by
  decide +kernel
def t117106 : CertTree := (.conflictDup 1 3 6 8)
theorem t117106_ok : checkTreeNode 12 85 11 [3,6,8,0,1,0,4,10,0,5,2] [] [] t117106 = true := by
  decide +kernel
def t117105 : CertTree := (.conflictDup 1 3 5 7)
theorem t117105_ok : checkTreeNode 12 85 11 [3,6,8,0,1,10,4,0,0,5,2] [] [] t117105 = true := by
  decide +kernel
def t117104 : CertTree := (.dual 33 [(1,p 0x175ca41c89062873103186),(1,p 0xbae4a0e4473143988),(2,p 0xbae4a0e4473143188),(1,p 0xba6420e3c73143188)] [])
theorem t117104_ok : checkTreeNode 12 85 11 [3,6,8,10,1,0,4,0,0,5,2] [] [] t117104 = true := by
  decide +kernel
def t117103 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t117103_ok : checkTreeNode 12 85 11 [3,6,8,0,1,0,4,0,0,5,2] [10] [] t117103 = true := by
  decide +kernel
def t117102 : CertTree := (.branch false t157064 [(3,t157065),(5,t157066),(8,t157067)])
theorem t117102_ok : checkTreeNode 12 85 11 [3,7,5,0,1,0,4,9,0,6,2] [] [] t117102 = true := by
  dsimp only [t117102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157064_ok,t157065_ok,t157066_ok,t157067_ok]
  decide +kernel
def t117101 : CertTree := (.dual 11 [(1,p 0x890628f2c518820c2),(1,p 0x78c628b1c318818c2)] [])
theorem t117101_ok : checkTreeNode 12 85 11 [3,5,0,0,1,0,4,10,6,7,2] [] [] t117101 = true := by
  decide +kernel
def t117100 : CertTree := (.conflictDup 4 7 8 11)
theorem t117100_ok : checkTreeNode 12 85 11 [3,5,0,0,1,10,4,0,6,7,2] [] [] t117100 = true := by
  decide +kernel
def t117099 : CertTree := (.advance 3 5 t157063)
theorem t117099_ok : checkTreeNode 12 85 11 [3,5,0,10,1,0,4,0,6,7,2] [] [] t117099 = true := by
  dsimp only [t117099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157063_ok]
  decide +kernel
def t117098 : CertTree := (.conflictDup 1 3 8 11)
theorem t117098_ok : checkTreeNode 12 85 11 [3,5,10,0,1,0,4,0,6,7,2] [] [] t117098 = true := by
  decide +kernel
def t117097 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t117097_ok : checkTreeNode 12 85 11 [3,5,0,0,1,0,4,0,6,7,2] [10] [] t117097 = true := by
  decide +kernel
def t117096 : CertTree := (.advance 1 3 t157062)
theorem t117096_ok : checkTreeNode 12 85 11 [3,5,6,0,1,0,4,0,10,7,2] [] [] t117096 = true := by
  dsimp only [t117096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157062_ok]
  decide +kernel
def t117095 : CertTree := (.conflictDup 0 3 6 8)
theorem t117095_ok : checkTreeNode 12 85 11 [3,5,6,0,1,0,4,10,0,7,2] [] [] t117095 = true := by
  decide +kernel
def t117094 : CertTree := (.conflictDup 0 3 5 7)
theorem t117094_ok : checkTreeNode 12 85 11 [3,5,6,0,1,10,4,0,0,7,2] [] [] t117094 = true := by
  decide +kernel
def t117093 : CertTree := (.conflictDup 1 3 3 5)
theorem t117093_ok : checkTreeNode 12 85 11 [3,5,6,10,1,0,4,0,0,7,2] [] [] t117093 = true := by
  decide +kernel
def t117092 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t117092_ok : checkTreeNode 12 85 11 [3,5,6,0,1,0,4,0,0,7,2] [10] [] t117092 = true := by
  decide +kernel
def t117091 : CertTree := (.branch false t157057 [(3,t157058),(6,t157059),(7,t157060),(8,t157061)])
theorem t117091_ok : checkTreeNode 12 85 11 [3,7,9,0,1,4,0,0,0,6,2] [] [] t117091 = true := by
  dsimp only [t117091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157057_ok,t157058_ok,t157059_ok,t157060_ok,t157061_ok]
  decide +kernel
def t78172 : CertTree := (.conflictDup 1 3 8 10)
theorem t78172_ok : checkTreeNode 12 85 10 [3,8,6,0,1,0,4,0,9,5,2] [] [] t78172 = true := by
  decide +kernel
def t78171 : CertTree := (.branch false t117118 [(3,t117119),(5,t117120),(8,t117121)])
theorem t78171_ok : checkTreeNode 12 85 10 [3,8,6,0,1,0,4,9,0,5,2] [] [] t78171 = true := by
  dsimp only [t78171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117118_ok,t117119_ok,t117120_ok,t117121_ok]
  decide +kernel
def t78170 : CertTree := (.conflictDup 1 3 4 7)
theorem t78170_ok : checkTreeNode 12 85 10 [3,8,6,0,1,9,4,0,0,5,2] [] [] t78170 = true := by
  decide +kernel
def t78169 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t78169_ok : checkTreeNode 12 85 10 [3,8,6,9,1,0,4,0,0,5,2] [] [] t78169 = true := by
  decide +kernel
def t78168 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t78168_ok : checkTreeNode 12 85 10 [3,8,6,0,1,0,4,0,0,5,2] [9] [] t78168 = true := by
  decide +kernel
def t78167 : CertTree := (.branch false t117113 [(2,t117114),(3,t117115),(5,t117116),(7,t117117)])
theorem t78167_ok : checkTreeNode 12 85 10 [3,6,0,0,1,0,4,0,8,5,2] [] [] t78167 = true := by
  dsimp only [t78167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117113_ok,t117114_ok,t117115_ok,t117116_ok,t117117_ok]
  decide +kernel
def t78166 : CertTree := (.branch false t117108 [(2,t117109),(3,t117110),(5,t117111),(8,t117112)])
theorem t78166_ok : checkTreeNode 12 85 10 [3,6,0,0,1,0,4,8,0,5,2] [] [] t78166 = true := by
  dsimp only [t78166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117108_ok,t117109_ok,t117110_ok,t117111_ok,t117112_ok]
  decide +kernel
def t78165 : CertTree := (.branch false t117103 [(3,t117104),(5,t117105),(7,t117106),(8,t117107)])
theorem t78165_ok : checkTreeNode 12 85 10 [3,6,8,0,1,0,4,0,0,5,2] [] [] t78165 = true := by
  dsimp only [t78165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117103_ok,t117104_ok,t117105_ok,t117106_ok,t117107_ok]
  decide +kernel
def t78164 : CertTree := (.conflictDup 6 8 8 11)
theorem t78164_ok : checkTreeNode 12 85 10 [3,7,0,0,1,0,4,9,5,6,2] [] [] t78164 = true := by
  decide +kernel
def t78163 : CertTree := (.conflictDup 5 7 8 11)
theorem t78163_ok : checkTreeNode 12 85 10 [3,7,0,0,1,9,4,0,5,6,2] [] [] t78163 = true := by
  decide +kernel
def t78162 : CertTree := (.conflictDup 0 2 3 5)
theorem t78162_ok : checkTreeNode 12 85 10 [3,7,0,9,1,0,4,0,5,6,2] [] [] t78162 = true := by
  decide +kernel
def t78161 : CertTree := (.dual 8 [(1,p 0xa92838f1cc5162906),(1,p 0x990838f1cc5162906)] [])
theorem t78161_ok : checkTreeNode 12 85 10 [3,7,9,0,1,0,4,0,5,6,2] [] [] t78161 = true := by
  decide +kernel
def t78160 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t78160_ok : checkTreeNode 12 85 10 [3,7,0,0,1,0,4,0,5,6,2] [9] [] t78160 = true := by
  decide +kernel
def t78159 : CertTree := (.conflictDup 0 3 8 10)
theorem t78159_ok : checkTreeNode 12 85 10 [3,7,5,0,1,0,4,0,9,6,2] [] [] t78159 = true := by
  decide +kernel
def t78158 : CertTree := (.advance 0 2 t117102)
theorem t78158_ok : checkTreeNode 12 85 10 [3,7,5,0,1,0,4,9,0,6,2] [] [] t78158 = true := by
  dsimp only [t78158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117102_ok]
  decide +kernel
def t78157 : CertTree := (.conflictDup 0 2 4 6)
theorem t78157_ok : checkTreeNode 12 85 10 [3,7,5,0,1,9,4,0,0,6,2] [] [] t78157 = true := by
  decide +kernel
def t78156 : CertTree := (.conflictDup 0 2 3 5)
theorem t78156_ok : checkTreeNode 12 85 10 [3,7,5,9,1,0,4,0,0,6,2] [] [] t78156 = true := by
  decide +kernel
def t78155 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t78155_ok : checkTreeNode 12 85 10 [3,7,5,0,1,0,4,0,0,6,2] [9] [] t78155 = true := by
  decide +kernel
def t78154 : CertTree := (.branch false t117097 [(2,t117098),(3,t117099),(5,t117100),(7,t117101)])
theorem t78154_ok : checkTreeNode 12 85 10 [3,5,0,0,1,0,4,0,6,7,2] [] [] t78154 = true := by
  dsimp only [t78154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117097_ok,t117098_ok,t117099_ok,t117100_ok,t117101_ok]
  decide +kernel
def t78153 : CertTree := (.branch false t117092 [(3,t117093),(5,t117094),(7,t117095),(8,t117096)])
theorem t78153_ok : checkTreeNode 12 85 10 [3,5,6,0,1,0,4,0,0,7,2] [] [] t78153 = true := by
  dsimp only [t78153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117092_ok,t117093_ok,t117094_ok,t117095_ok,t117096_ok]
  decide +kernel
def t78152 : CertTree := (.dual 10000 [(3333,p 0x4cf1ce60e728d1c318818c2),(3334,p 0x4210)] [])
theorem t78152_ok : checkTreeNode 12 85 10 [3,7,0,0,1,4,0,0,9,6,2] [] [] t78152 = true := by
  decide +kernel
def t78151 : CertTree := (.dual 2500 [(118,p 0xb9694172ce61672913c618830c2),(47,p 0xb96941320e610728f34618830c2),(59,p 0x25291618c6),(342,p 0x94a418c6)] [])
theorem t78151_ok : checkTreeNode 12 85 10 [3,7,0,0,1,4,0,9,0,6,2] [] [] t78151 = true := by
  decide +kernel
def t78150 : CertTree := (.dual 9994 [(169,p 0xbae5a0e2d061682913c718830c2),(170,p 0xbae5a0e29061482913c718830c2),(169,p 0xbae5a0e29061482913c618830c2),(1017,p 0x2e890838b1c318818c2)] [])
theorem t78150_ok : checkTreeNode 12 85 10 [3,7,0,0,1,4,9,0,0,6,2] [] [] t78150 = true := by
  decide +kernel
def t78149 : CertTree := (.conflictDup 0 2 3 5)
theorem t78149_ok : checkTreeNode 12 85 10 [3,7,0,9,1,4,0,0,0,6,2] [] [] t78149 = true := by
  decide +kernel
def t78148 : CertTree := (.advance 0 2 t117091)
theorem t78148_ok : checkTreeNode 12 85 10 [3,7,9,0,1,4,0,0,0,6,2] [] [] t78148 = true := by
  dsimp only [t78148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117091_ok]
  decide +kernel
def t78147 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t78147_ok : checkTreeNode 12 85 10 [3,7,0,0,1,4,0,0,0,6,2] [9] [] t78147 = true := by
  decide +kernel
def t42457 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t42457_ok : checkTreeNode 12 85 9 [3,0,0,0,1,0,4,8,6,5,2] [] [] t42457 = true := by
  decide +kernel
def t42456 : CertTree := (.conflictDup 4 7 8 11)
theorem t42456_ok : checkTreeNode 12 85 9 [3,0,0,0,1,8,4,0,6,5,2] [] [] t42456 = true := by
  decide +kernel
def t42455 : CertTree := (.dual 10000 [(857,p 0x5cb41c99062873106962882),(286,p 0x44841c78e628631058e1882)] [])
theorem t42455_ok : checkTreeNode 12 85 9 [3,0,0,8,1,0,4,0,6,5,2] [] [] t42455 = true := by
  decide +kernel
def t42454 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t42454_ok : checkTreeNode 12 85 9 [3,0,8,0,1,0,4,0,6,5,2] [] [] t42454 = true := by
  decide +kernel
def t42453 : CertTree := (.conflictDup 0 2 8 10)
theorem t42453_ok : checkTreeNode 12 85 9 [3,8,0,0,1,0,4,0,6,5,2] [] [] t42453 = true := by
  decide +kernel
def t42452 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t42452_ok : checkTreeNode 12 85 9 [3,0,0,0,1,0,4,0,6,5,2] [8] [] t42452 = true := by
  decide +kernel
def t42451 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t42451_ok : checkTreeNode 12 85 9 [3,0,6,0,1,0,4,0,8,5,2] [] [] t42451 = true := by
  decide +kernel
def t42450 : CertTree := (.dual 11 [(1,p 0xb96940b49c992628f1883162882)] [])
theorem t42450_ok : checkTreeNode 12 85 9 [3,0,6,0,1,0,4,8,0,5,2] [] [] t42450 = true := by
  decide +kernel
def t42449 : CertTree := (.dual 101 [(3,p 0xbae5a0e2d0616829120831e3082),(2,p 0xbae5a0e290610828f1c831a3082),(11,p 0x2e890838910830e1882),(1,p 0x1321080e1882)] [])
theorem t42449_ok : checkTreeNode 12 85 9 [3,0,6,0,1,8,4,0,0,5,2] [] [] t42449 = true := by
  decide +kernel
def t42448 : CertTree := (.dual 10000 [(106,p 0xbae5a0e5cb314418820c31e3882),(639,p 0x5d72d0722418a1cc4162882),(851,p 0x2e890838f18c50e1882),(106,p 0x25290a1082)] [])
theorem t42448_ok : checkTreeNode 12 85 9 [3,0,6,8,1,0,4,0,0,5,2] [] [] t42448 = true := by
  decide +kernel
def t42447 : CertTree := (.branch false t78168 [(3,t78169),(5,t78170),(7,t78171),(8,t78172)])
theorem t42447_ok : checkTreeNode 12 85 9 [3,8,6,0,1,0,4,0,0,5,2] [] [] t42447 = true := by
  dsimp only [t42447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78168_ok,t78169_ok,t78170_ok,t78171_ok,t78172_ok]
  decide +kernel
def t42446 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t42446_ok : checkTreeNode 12 85 9 [3,0,6,0,1,0,4,0,0,5,2] [8] [] t42446 = true := by
  decide +kernel
def t42445 : CertTree := (.advance 0 2 t78167)
theorem t42445_ok : checkTreeNode 12 85 9 [3,6,0,0,1,0,4,0,8,5,2] [] [] t42445 = true := by
  dsimp only [t42445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78167_ok]
  decide +kernel
def t42444 : CertTree := (.advance 0 2 t78166)
theorem t42444_ok : checkTreeNode 12 85 9 [3,6,0,0,1,0,4,8,0,5,2] [] [] t42444 = true := by
  dsimp only [t42444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78166_ok]
  decide +kernel
def t42443 : CertTree := (.conflictDup 0 2 4 6)
theorem t42443_ok : checkTreeNode 12 85 9 [3,6,0,0,1,8,4,0,0,5,2] [] [] t42443 = true := by
  decide +kernel
def t42442 : CertTree := (.conflictDup 0 2 3 5)
theorem t42442_ok : checkTreeNode 12 85 9 [3,6,0,8,1,0,4,0,0,5,2] [] [] t42442 = true := by
  decide +kernel
def t42441 : CertTree := (.advance 0 2 t78165)
theorem t42441_ok : checkTreeNode 12 85 9 [3,6,8,0,1,0,4,0,0,5,2] [] [] t42441 = true := by
  dsimp only [t42441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78165_ok]
  decide +kernel
def t42440 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t42440_ok : checkTreeNode 12 85 9 [3,6,0,0,1,0,4,0,0,5,2] [8] [] t42440 = true := by
  decide +kernel
def t42439 : CertTree := (.branch false t78160 [(2,t78161),(3,t78162),(5,t78163),(7,t78164)])
theorem t42439_ok : checkTreeNode 12 85 9 [3,7,0,0,1,0,4,0,5,6,2] [] [] t42439 = true := by
  dsimp only [t42439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78160_ok,t78161_ok,t78162_ok,t78163_ok,t78164_ok]
  decide +kernel
def t42438 : CertTree := (.branch false t78155 [(3,t78156),(5,t78157),(7,t78158),(8,t78159)])
theorem t42438_ok : checkTreeNode 12 85 9 [3,7,5,0,1,0,4,0,0,6,2] [] [] t42438 = true := by
  dsimp only [t42438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78155_ok,t78156_ok,t78157_ok,t78158_ok,t78159_ok]
  decide +kernel
def t42437 : CertTree := (.advance 9 11 t78154)
theorem t42437_ok : checkTreeNode 12 85 9 [3,5,0,0,1,0,4,0,6,7,2] [] [] t42437 = true := by
  dsimp only [t42437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78154_ok]
  decide +kernel
def t42436 : CertTree := (.advance 9 11 t78153)
theorem t42436_ok : checkTreeNode 12 85 9 [3,5,6,0,1,0,4,0,0,7,2] [] [] t42436 = true := by
  dsimp only [t42436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78153_ok]
  decide +kernel
def t42435 : CertTree := (.branch false t78147 [(2,t78148),(3,t78149),(6,t78150),(7,t78151),(8,t78152)])
theorem t42435_ok : checkTreeNode 12 85 9 [3,7,0,0,1,4,0,0,0,6,2] [] [] t42435 = true := by
  dsimp only [t42435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78147_ok,t78148_ok,t78149_ok,t78150_ok,t78151_ok,t78152_ok]
  decide +kernel
def t21241 : CertTree := (.branch false t42452 [(1,t42453),(2,t42454),(3,t42455),(5,t42456),(7,t42457)])
theorem t21241_ok : checkTreeNode 12 85 8 [3,0,0,0,1,0,4,0,6,5,2] [] [] t21241 = true := by
  dsimp only [t21241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42452_ok,t42453_ok,t42454_ok,t42455_ok,t42456_ok,t42457_ok]
  decide +kernel
def t21240 : CertTree := (.branch false t42446 [(1,t42447),(3,t42448),(5,t42449),(7,t42450),(8,t42451)])
theorem t21240_ok : checkTreeNode 12 85 8 [3,0,6,0,1,0,4,0,0,5,2] [] [] t21240 = true := by
  dsimp only [t21240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42446_ok,t42447_ok,t42448_ok,t42449_ok,t42450_ok,t42451_ok]
  decide +kernel
def t21239 : CertTree := (.branch false t42440 [(2,t42441),(3,t42442),(5,t42443),(7,t42444),(8,t42445)])
theorem t21239_ok : checkTreeNode 12 85 8 [3,6,0,0,1,0,4,0,0,5,2] [] [] t21239 = true := by
  dsimp only [t21239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42440_ok,t42441_ok,t42442_ok,t42443_ok,t42444_ok,t42445_ok]
  decide +kernel
def t21238 : CertTree := (.conflictDup 6 8 8 10)
theorem t21238_ok : checkTreeNode 12 85 8 [3,0,0,0,1,0,4,7,5,6,2] [] [] t21238 = true := by
  decide +kernel
def t21237 : CertTree := (.conflictDup 4 6 9 11)
theorem t21237_ok : checkTreeNode 12 85 8 [3,0,0,0,1,7,4,0,5,6,2] [] [] t21237 = true := by
  decide +kernel
def t21236 : CertTree := (.conflictDup 3 5 9 11)
theorem t21236_ok : checkTreeNode 12 85 8 [3,0,0,7,1,0,4,0,5,6,2] [] [] t21236 = true := by
  decide +kernel
def t21235 : CertTree := (.dual 16 [(1,p 0x5ca41c78e628b14830e1882),(3,p 0x4c841c78e628b14830e1882)] [])
theorem t21235_ok : checkTreeNode 12 85 8 [3,0,7,0,1,0,4,0,5,6,2] [] [] t21235 = true := by
  decide +kernel
def t21234 : CertTree := (.advance 9 11 t42439)
theorem t21234_ok : checkTreeNode 12 85 8 [3,7,0,0,1,0,4,0,5,6,2] [] [] t21234 = true := by
  dsimp only [t21234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42439_ok]
  decide +kernel
def t21233 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t21233_ok : checkTreeNode 12 85 8 [3,0,0,0,1,0,4,0,5,6,2] [7] [] t21233 = true := by
  decide +kernel
def t21232 : CertTree := (.conflictDup 0 2 9 11)
theorem t21232_ok : checkTreeNode 12 85 8 [3,6,0,0,1,0,4,0,5,7,2] [] [] t21232 = true := by
  decide +kernel
def t21231 : CertTree := (.dual 10000 [(833,p 0x172d4916a40a51c890628f2c518828c2),(834,p 0x5cb52478e628b1c318818c2)] [])
theorem t21231_ok : checkTreeNode 12 85 8 [3,6,0,0,1,0,4,7,5,0,2] [] [] t21231 = true := by
  decide +kernel
def t21230 : CertTree := (.dual 10003 [(388,p 0x172d492e5a0e2d061682933c718838c2),(33,p 0x172d492e5a0e25061282913c718838c2),(129,p 0xb96a491210710830b1c318818c2),(971,p 0x5cb524890838b1c318818c2),(129,p 0xb528890838b1c318818c2)] [])
theorem t21230_ok : checkTreeNode 12 85 8 [3,6,0,0,1,7,4,0,5,0,2] [] [] t21230 = true := by
  decide +kernel
def t21229 : CertTree := (.dual 10003 [(577,p 0x172d492e5a0e4c8314398834518828c2),(449,p 0x172d492e4a0e3c731439882c518828c2),(192,p 0x5cb5244a1034631418c6),(577,p 0x2e529221081a318a),(192,p 0x5294)] [])
theorem t21229_ok : checkTreeNode 12 85 8 [3,6,0,7,1,0,4,0,5,0,2] [] [] t21229 = true := by
  decide +kernel
def t21228 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t21228_ok : checkTreeNode 12 85 8 [3,6,7,0,1,0,4,0,5,0,2] [] [] t21228 = true := by
  decide +kernel
def t21227 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t21227_ok : checkTreeNode 12 85 8 [3,6,0,0,1,0,4,0,5,0,2] [7] [] t21227 = true := by
  decide +kernel
def t21226 : CertTree := (.dual 16 [(1,p 0x5ca41c78e628b14830e1882),(3,p 0x4c841c78e628b14830e1882)] [])
theorem t21226_ok : checkTreeNode 12 85 8 [3,0,5,0,1,0,4,0,7,6,2] [] [] t21226 = true := by
  decide +kernel
def t21225 : CertTree := (.dual 9998 [(72,p 0xb96940b49cb96629120831e3082),(719,p 0xb96940b49c990628f1883162882),(216,p 0xb96940a49c890628b14830e1882),(2590,p 0x1084)] [])
theorem t21225_ok : checkTreeNode 12 85 8 [3,0,5,0,1,0,4,7,0,6,2] [] [] t21225 = true := by
  decide +kernel
def t21224 : CertTree := (.conflictDup 4 6 9 11)
theorem t21224_ok : checkTreeNode 12 85 8 [3,0,5,0,1,7,4,0,0,6,2] [] [] t21224 = true := by
  decide +kernel
def t21223 : CertTree := (.conflictDup 3 5 9 11)
theorem t21223_ok : checkTreeNode 12 85 8 [3,0,5,7,1,0,4,0,0,6,2] [] [] t21223 = true := by
  decide +kernel
def t21222 : CertTree := (.advance 9 11 t42438)
theorem t21222_ok : checkTreeNode 12 85 8 [3,7,5,0,1,0,4,0,0,6,2] [] [] t21222 = true := by
  dsimp only [t21222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42438_ok]
  decide +kernel
def t21221 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t21221_ok : checkTreeNode 12 85 8 [3,0,5,0,1,0,4,0,0,6,2] [7] [] t21221 = true := by
  decide +kernel
def t21220 : CertTree := (.conflictDup 0 2 9 11)
theorem t21220_ok : checkTreeNode 12 85 8 [3,6,5,0,1,0,4,0,0,7,2] [] [] t21220 = true := by
  decide +kernel
def t21219 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t21219_ok : checkTreeNode 12 85 8 [3,6,5,0,1,0,4,0,7,0,2] [] [] t21219 = true := by
  decide +kernel
def t21218 : CertTree := (.conflictDup 1 3 6 8)
theorem t21218_ok : checkTreeNode 12 85 8 [3,6,5,0,1,0,4,7,0,0,2] [] [] t21218 = true := by
  decide +kernel
def t21217 : CertTree := (.conflictDup 1 3 5 7)
theorem t21217_ok : checkTreeNode 12 85 8 [3,6,5,0,1,7,4,0,0,0,2] [] [] t21217 = true := by
  decide +kernel
def t21216 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t21216_ok : checkTreeNode 12 85 8 [3,6,5,7,1,0,4,0,0,0,2] [] [] t21216 = true := by
  decide +kernel
def t21215 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t21215_ok : checkTreeNode 12 85 8 [3,6,5,0,1,0,4,0,0,0,2] [7] [] t21215 = true := by
  decide +kernel
def t21214 : CertTree := (.advance 0 2 t42437)
theorem t21214_ok : checkTreeNode 12 85 8 [3,5,0,0,1,0,4,0,6,7,2] [] [] t21214 = true := by
  dsimp only [t21214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42437_ok]
  decide +kernel
def t21213 : CertTree := (.dual 10000 [(833,p 0x172d4916a40a51c890628f2c518828c2),(834,p 0x5cb52478e628b1c318818c2)] [])
theorem t21213_ok : checkTreeNode 12 85 8 [3,5,0,0,1,0,4,7,6,0,2] [] [] t21213 = true := by
  decide +kernel
def t21212 : CertTree := (.conflictDup 0 2 4 6)
theorem t21212_ok : checkTreeNode 12 85 8 [3,5,0,0,1,7,4,0,6,0,2] [] [] t21212 = true := by
  decide +kernel
def t21211 : CertTree := (.conflictDup 0 2 3 5)
theorem t21211_ok : checkTreeNode 12 85 8 [3,5,0,7,1,0,4,0,6,0,2] [] [] t21211 = true := by
  decide +kernel
def t21210 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t21210_ok : checkTreeNode 12 85 8 [3,5,7,0,1,0,4,0,6,0,2] [] [] t21210 = true := by
  decide +kernel
def t21209 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t21209_ok : checkTreeNode 12 85 8 [3,5,0,0,1,0,4,0,6,0,2] [7] [] t21209 = true := by
  decide +kernel
def t21208 : CertTree := (.advance 0 2 t42436)
theorem t21208_ok : checkTreeNode 12 85 8 [3,5,6,0,1,0,4,0,0,7,2] [] [] t21208 = true := by
  dsimp only [t21208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42436_ok]
  decide +kernel
def t21207 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t21207_ok : checkTreeNode 12 85 8 [3,5,6,0,1,0,4,0,7,0,2] [] [] t21207 = true := by
  decide +kernel
def t21206 : CertTree := (.conflictDup 1 3 6 8)
theorem t21206_ok : checkTreeNode 12 85 8 [3,5,6,0,1,0,4,7,0,0,2] [] [] t21206 = true := by
  decide +kernel
def t21205 : CertTree := (.conflictDup 1 3 5 7)
theorem t21205_ok : checkTreeNode 12 85 8 [3,5,6,0,1,7,4,0,0,0,2] [] [] t21205 = true := by
  decide +kernel
def t21204 : CertTree := (.conflictDup 0 2 3 5)
theorem t21204_ok : checkTreeNode 12 85 8 [3,5,6,7,1,0,4,0,0,0,2] [] [] t21204 = true := by
  decide +kernel
def t21203 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t21203_ok : checkTreeNode 12 85 8 [3,5,6,0,1,0,4,0,0,0,2] [7] [] t21203 = true := by
  decide +kernel
def t21202 : CertTree := (.dual 10005 [(417,p 0xbae59cc2ce52279a3082),(625,p 0xb9e39cc1ce51a58e1882),(208,p 0x99e39cc1ce51a38e1882),(833,p 0xe1084),(1667,p 0x1084)] [])
theorem t21202_ok : checkTreeNode 12 85 8 [3,0,0,0,1,4,0,0,7,6,2] [] [] t21202 = true := by
  decide +kernel
def t21201 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e51a68e1882)] [])
theorem t21201_ok : checkTreeNode 12 85 8 [3,0,0,0,1,4,0,7,0,6,2] [] [] t21201 = true := by
  decide +kernel
def t21200 : CertTree := (.dual 9998 [(294,p 0x175cb41c520c29052279a3082),(294,p 0x175ca41c4a0c25051e69a3082),(294,p 0x5d321071a38e1882),(294,p 0x1725081a38e1882),(883,p 0x4c842038a1082)] [])
theorem t21200_ok : checkTreeNode 12 85 8 [3,0,0,0,1,4,7,0,0,6,2] [] [] t21200 = true := by
  decide +kernel
def t21199 : CertTree := (.conflictDup 3 5 9 11)
theorem t21199_ok : checkTreeNode 12 85 8 [3,0,0,7,1,4,0,0,0,6,2] [] [] t21199 = true := by
  decide +kernel
def t21198 : CertTree := (.dual 10003 [(208,p 0x175d72ce616728f1c831a3082),(209,p 0x175d728e614728f1c831a3082),(833,p 0x175511ce60e728d14830e1882),(417,p 0x84201084),(2083,p 0x1084)] [])
theorem t21198_ok : checkTreeNode 12 85 8 [3,0,7,0,1,4,0,0,0,6,2] [] [] t21198 = true := by
  decide +kernel
def t21197 : CertTree := (.advance 9 11 t42435)
theorem t21197_ok : checkTreeNode 12 85 8 [3,7,0,0,1,4,0,0,0,6,2] [] [] t21197 = true := by
  dsimp only [t21197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42435_ok]
  decide +kernel
def t21196 : CertTree := (.dual 48 [(2,p 0x2ebae49cc20e51e6962882),(1,p 0x2eba641cc1ce51a5922082),(2,p 0x2eba241cc1ce51a4922082),(3,p 0x174511ce61638e1882),(1,p 0x2239ce10840a1082)] [])
theorem t21196_ok : checkTreeNode 12 85 8 [3,0,0,0,1,4,0,0,0,6,2] [7] [] t21196 = true := by
  decide +kernel
def t10138 : CertTree := (.advance 9 11 t21241)
theorem t10138_ok : checkTreeNode 12 85 7 [3,0,0,0,1,0,4,0,6,5,2] [] [] t10138 = true := by
  dsimp only [t10138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21241_ok]
  decide +kernel
def t10137 : CertTree := (.dual 10003 [(513,p 0x172d2816939324c5226962882),(256,p 0x172d2816939120c51e5962882),(257,p 0x172d2814939120c51a58e1882),(1282,p 0x38a1082),(256,p 0x1084)] [])
theorem t10137_ok : checkTreeNode 12 85 7 [3,0,0,0,1,0,4,6,0,5,2] [] [] t10137 = true := by
  decide +kernel
def t10136 : CertTree := (.conflictDup 4 6 9 11)
theorem t10136_ok : checkTreeNode 12 85 7 [3,0,0,0,1,6,4,0,0,5,2] [] [] t10136 = true := by
  decide +kernel
def t10135 : CertTree := (.conflictDup 3 5 9 11)
theorem t10135_ok : checkTreeNode 12 85 7 [3,0,0,6,1,0,4,0,0,5,2] [] [] t10135 = true := by
  decide +kernel
def t10134 : CertTree := (.advance 9 11 t21240)
theorem t10134_ok : checkTreeNode 12 85 7 [3,0,6,0,1,0,4,0,0,5,2] [] [] t10134 = true := by
  dsimp only [t10134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21240_ok]
  decide +kernel
def t10133 : CertTree := (.advance 9 11 t21239)
theorem t10133_ok : checkTreeNode 12 85 7 [3,6,0,0,1,0,4,0,0,5,2] [] [] t10133 = true := by
  dsimp only [t10133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21239_ok]
  decide +kernel
def t10132 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t10132_ok : checkTreeNode 12 85 7 [3,0,0,0,1,0,4,0,0,5,2] [6] [] t10132 = true := by
  decide +kernel
def t10131 : CertTree := (.branch false t21233 [(1,t21234),(2,t21235),(3,t21236),(5,t21237),(7,t21238)])
theorem t10131_ok : checkTreeNode 12 85 7 [3,0,0,0,1,0,4,0,5,6,2] [] [] t10131 = true := by
  dsimp only [t10131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21233_ok,t21234_ok,t21235_ok,t21236_ok,t21237_ok,t21238_ok]
  decide +kernel
def t10130 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39320c51e6962882),(1,p 0x172d4916a4111cc51a5922082),(2,p 0x172d4916a4111cc51a4922082),(3,p 0xb96a48f18c51638e1882),(1,p 0xb528318c10840a1082)] [])
theorem t10130_ok : checkTreeNode 12 85 7 [3,0,0,0,1,0,4,6,5,0,2] [] [] t10130 = true := by
  decide +kernel
def t10129 : CertTree := (.dual 9998 [(294,p 0x2e5a925cb41c520c29052279a3082),(294,p 0x2e5a925ca41c4a0c25051e69a3082),(294,p 0xb96a49321071a38e1882),(294,p 0x2e5a9225081a38e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t10129_ok : checkTreeNode 12 85 7 [3,0,0,0,1,6,4,0,5,0,2] [] [] t10129 = true := by
  decide +kernel
def t10128 : CertTree := (.dual 9998 [(188,p 0x2e5a925cb41c99062873107962882),(601,p 0x2e5a925cb41c99062873106962882),(188,p 0x2e5a9254941c89062873106962882),(38,p 0x5cb52478e628731038a1082)] [])
theorem t10128_ok : checkTreeNode 12 85 7 [3,0,0,6,1,0,4,0,5,0,2] [] [] t10128 = true := by
  decide +kernel
def t10127 : CertTree := (.dual 9999 [(333,p 0x2e5a925cb41c990628f1883162882),(667,p 0x2e5a9254941c78e628b14830e1882),(833,p 0x2e5a924c841c78e628b14830e1882),(167,p 0xb96a49321071e398a14840e1882)] [])
theorem t10127_ok : checkTreeNode 12 85 7 [3,0,6,0,1,0,4,0,5,0,2] [] [] t10127 = true := by
  decide +kernel
def t10126 : CertTree := (.branch false t21227 [(2,t21228),(3,t21229),(5,t21230),(7,t21231),(9,t21232)])
theorem t10126_ok : checkTreeNode 12 85 7 [3,6,0,0,1,0,4,0,5,0,2] [] [] t10126 = true := by
  dsimp only [t10126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21227_ok,t21228_ok,t21229_ok,t21230_ok,t21231_ok,t21232_ok]
  decide +kernel
def t10125 : CertTree := (.dual 48 [(2,p 0x5cb524b96839320c51e6962882),(1,p 0x5cb524b9283911cc51a5922082),(2,p 0x5cb524b9083911cc51a4922082),(3,p 0x5cb524890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t10125_ok : checkTreeNode 12 85 7 [3,0,0,0,1,0,4,0,5,0,2] [6] [] t10125 = true := by
  decide +kernel
def t10124 : CertTree := (.branch false t21221 [(1,t21222),(3,t21223),(5,t21224),(7,t21225),(8,t21226)])
theorem t10124_ok : checkTreeNode 12 85 7 [3,0,5,0,1,0,4,0,0,6,2] [] [] t10124 = true := by
  dsimp only [t10124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21221_ok,t21222_ok,t21223_ok,t21224_ok,t21225_ok,t21226_ok]
  decide +kernel
def t10123 : CertTree := (.dual 9999 [(333,p 0x2e5a925cb41c990628f1883162882),(667,p 0x2e5a9254941c78e628b14830e1882),(833,p 0x2e5a924c841c78e628b14830e1882),(167,p 0xb96a49321071e398a14840e1882)] [])
theorem t10123_ok : checkTreeNode 12 85 7 [3,0,5,0,1,0,4,0,6,0,2] [] [] t10123 = true := by
  decide +kernel
def t10122 : CertTree := (.dual 9999 [(323,p 0x2eb96940b49c990628f1883162882),(483,p 0x2eb96940b49c990628d1883162882),(323,p 0x2eb94940949c890628b1483121882),(484,p 0x5a9418c60e1882)] [])
theorem t10122_ok : checkTreeNode 12 85 7 [3,0,5,0,1,0,4,6,0,0,2] [] [] t10122 = true := by
  decide +kernel
def t10121 : CertTree := (.dual 9998 [(294,p 0x2ebae5a0e29061482911c831a3082),(294,p 0x2ebae520e250612828f18831a3082),(294,p 0x2eba6420e18840e1882),(294,p 0xbae4a1018840e1882),(883,p 0x5d321080a1082),(882,p 0x5294)] [])
theorem t10121_ok : checkTreeNode 12 85 7 [3,0,5,0,1,6,4,0,0,0,2] [] [] t10121 = true := by
  decide +kernel
def t10120 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398818c3162882),(1,p 0x175d7250722398a18c4122082),(2,p 0x175d7210722398a18c4122082),(3,p 0xbae890838f18c50e1882),(1,p 0xb528421018c60a1082)] [])
theorem t10120_ok : checkTreeNode 12 85 7 [3,0,5,6,1,0,4,0,0,0,2] [] [] t10120 = true := by
  decide +kernel
def t10119 : CertTree := (.branch false t21215 [(3,t21216),(5,t21217),(7,t21218),(8,t21219),(9,t21220)])
theorem t10119_ok : checkTreeNode 12 85 7 [3,6,5,0,1,0,4,0,0,0,2] [] [] t10119 = true := by
  dsimp only [t10119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21215_ok,t21216_ok,t21217_ok,t21218_ok,t21219_ok,t21220_ok]
  decide +kernel
def t10118 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t10118_ok : checkTreeNode 12 85 7 [3,0,5,0,1,0,4,0,0,0,2] [6] [] t10118 = true := by
  decide +kernel
def t10117 : CertTree := (.conflictDup 0 2 9 11)
theorem t10117_ok : checkTreeNode 12 85 7 [3,5,0,0,1,0,4,0,0,6,2] [] [] t10117 = true := by
  decide +kernel
def t10116 : CertTree := (.branch false t21209 [(2,t21210),(3,t21211),(5,t21212),(7,t21213),(9,t21214)])
theorem t10116_ok : checkTreeNode 12 85 7 [3,5,0,0,1,0,4,0,6,0,2] [] [] t10116 = true := by
  dsimp only [t10116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21209_ok,t21210_ok,t21211_ok,t21212_ok,t21213_ok,t21214_ok]
  decide +kernel
def t10115 : CertTree := (.dual 10002 [(76,p 0x2eb96940b49cb96629144718838c2),(303,p 0x2eb96940b49c992628f34518828c2),(227,p 0x2eb96940b49c992628f2c518828c2),(303,p 0x2eb96940b49c990628f2c518828c2),(985,p 0xb52818c6)] [])
theorem t10115_ok : checkTreeNode 12 85 7 [3,5,0,0,1,0,4,6,0,0,2] [] [] t10115 = true := by
  decide +kernel
def t10114 : CertTree := (.dual 16 [(1,p 0x2ebae5a0e250612828f34618830c2),(1,p 0xbae990838d1c318818c2),(1,p 0x174c842018c6),(2,p 0x5294)] [])
theorem t10114_ok : checkTreeNode 12 85 7 [3,5,0,0,1,6,4,0,0,0,2] [] [] t10114 = true := by
  decide +kernel
def t10113 : CertTree := (.dual 10000 [(179,p 0x2ebae5a0e4c8314418834618828c2),(892,p 0x2ebae4a0e44731439882c518828c2),(1608,p 0x174c8420318c)] [])
theorem t10113_ok : checkTreeNode 12 85 7 [3,5,0,6,1,0,4,0,0,0,2] [] [] t10113 = true := by
  decide +kernel
def t10112 : CertTree := (.branch false t21203 [(3,t21204),(5,t21205),(7,t21206),(8,t21207),(9,t21208)])
theorem t10112_ok : checkTreeNode 12 85 7 [3,5,6,0,1,0,4,0,0,0,2] [] [] t10112 = true := by
  dsimp only [t10112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21203_ok,t21204_ok,t21205_ok,t21206_ok,t21207_ok,t21208_ok]
  decide +kernel
def t10111 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t10111_ok : checkTreeNode 12 85 7 [3,5,0,0,1,0,4,0,0,0,2] [6] [] t10111 = true := by
  decide +kernel
def t10110 : CertTree := (.branch false t21196 [(1,t21197),(2,t21198),(3,t21199),(6,t21200),(7,t21201),(8,t21202)])
theorem t10110_ok : checkTreeNode 12 85 7 [3,0,0,0,1,4,0,0,0,6,2] [] [] t10110 = true := by
  dsimp only [t10110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21196_ok,t21197_ok,t21198_ok,t21199_ok,t21200_ok,t21201_ok,t21202_ok]
  decide +kernel
def t10109 : CertTree := (.dual 9998 [(294,p 0x5cb524bae51cc28e52279a3082),(294,p 0x5cb524baa49cc24e51e69a3082),(294,p 0x5cb5249a239cc1ce51a38e1882),(294,p 0x5cb52499e39cc1ce51a38e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t10109_ok : checkTreeNode 12 85 7 [3,0,0,0,1,4,0,0,6,0,2] [] [] t10109 = true := by
  decide +kernel
def t10108 : CertTree := (.dual 9998 [(294,p 0x5d72d282e51cc28e52279a3082),(294,p 0x5d72d282a49cc24e51e69a3082),(294,p 0x5d725282239cc1ce51a38e1882),(294,p 0x5d725281e39cc1ce51a38e1882),(883,p 0x5c94a438a1082),(882,p 0x5294)] [])
theorem t10108_ok : checkTreeNode 12 85 7 [3,0,0,0,1,4,0,6,0,0,2] [] [] t10108 = true := by
  decide +kernel
def t10107 : CertTree := (.dual 9998 [(294,p 0x5d75cb41c520c29052279a3082),(294,p 0x5d75ca41c4a0c25051e69a3082),(294,p 0x175d321071a38e1882),(294,p 0x5d725081a38e1882),(883,p 0x174c842038a1082),(882,p 0x5294)] [])
theorem t10107_ok : checkTreeNode 12 85 7 [3,0,0,0,1,4,6,0,0,0,2] [] [] t10107 = true := by
  decide +kernel
def t10106 : CertTree := (.dual 9998 [(294,p 0x5d75d728e614728839079a3082),(294,p 0x5d75d524e612728739069a3082),(294,p 0x2eba688e730739438e1882),(294,p 0x2eba678e730739438e1882),(883,p 0x174c842038a1082),(882,p 0x5294)] [])
theorem t10106_ok : checkTreeNode 12 85 7 [3,0,0,6,1,4,0,0,0,0,2] [] [] t10106 = true := by
  decide +kernel
def t10105 : CertTree := (.dual 9998 [(294,p 0x5d75d728e61472911c831a3082),(294,p 0x5d75d524e612728f18831a3082),(294,p 0x175d344739839ca18840e1882),(294,p 0x175d33c739839ca18840e1882),(883,p 0x5d321080a1082),(882,p 0x5294)] [])
theorem t10105_ok : checkTreeNode 12 85 7 [3,0,6,0,1,4,0,0,0,0,2] [] [] t10105 = true := by
  decide +kernel
def t10104 : CertTree := (.dual 9998 [(294,p 0x5d75d728e61472913c618830c2),(294,p 0x5d75d524e612728f34618830c2),(294,p 0x5d74d11ce60e728d1c318818c2),(294,p 0x5d74cf1ce60e728d1c318818c2),(883,p 0x174c842018c6),(882,p 0x5294)] [])
theorem t10104_ok : checkTreeNode 12 85 7 [3,6,0,0,1,4,0,0,0,0,2] [] [] t10104 = true := by
  decide +kernel
def t10103 : CertTree := (.dual 48 [(2,p 0xbaebae49cc20e51e6962882),(1,p 0xbaeba641cc1ce51a5922082),(2,p 0xbaeba241cc1ce51a4922082),(3,p 0x5d74511ce61638e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t10103_ok : checkTreeNode 12 85 7 [3,0,0,0,1,4,0,0,0,0,2] [6] [] t10103 = true := by
  decide +kernel
def t4078 : CertTree := (.branch false t10132 [(1,t10133),(2,t10134),(3,t10135),(5,t10136),(7,t10137),(8,t10138)])
theorem t4078_ok : checkTreeNode 12 85 6 [3,0,0,0,1,0,4,0,0,5,2] [] [] t4078 = true := by
  dsimp only [t4078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10132_ok,t10133_ok,t10134_ok,t10135_ok,t10136_ok,t10137_ok,t10138_ok]
  decide +kernel
def t4077 : CertTree := (.branch false t10125 [(1,t10126),(2,t10127),(3,t10128),(5,t10129),(7,t10130),(9,t10131)])
theorem t4077_ok : checkTreeNode 12 85 6 [3,0,0,0,1,0,4,0,5,0,2] [] [] t4077 = true := by
  dsimp only [t4077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10125_ok,t10126_ok,t10127_ok,t10128_ok,t10129_ok,t10130_ok,t10131_ok]
  decide +kernel
def t4076 : CertTree := (.dual 10000 [(60,p 0x5d72d281693972cc5228a23882),(718,p 0x5d72d2816939320c51e6962882),(240,p 0x5d72d2814939120c51658e1882),(599,p 0xb52838a1082)] [])
theorem t4076_ok : checkTreeNode 12 85 6 [3,0,0,0,1,0,4,5,0,0,2] [] [] t4076 = true := by
  decide +kernel
def t4075 : CertTree := (.dual 9998 [(185,p 0x5d75cb41c5a0c2d052e8a24082),(185,p 0x5d75cb41c5a0c2d052279e3882),(1297,p 0x175d121071638e1882)] [])
theorem t4075_ok : checkTreeNode 12 85 6 [3,0,0,0,1,5,4,0,0,0,2] [] [] t4075 = true := by
  decide +kernel
def t4074 : CertTree := (.dual 10003 [(29,p 0x5d75cb41cb96628b31079e3882),(683,p 0x5d75cb41c99062873106962882),(269,p 0x5d754941c89062873106962882),(9,p 0x5d74c841c78e628731058e1882),(1000,p 0x1725290a1082)] [])
theorem t4074_ok : checkTreeNode 12 85 6 [3,0,0,5,1,0,4,0,0,0,2] [] [] t4074 = true := by
  decide +kernel
def t4073 : CertTree := (.branch false t10118 [(1,t10119),(3,t10120),(5,t10121),(7,t10122),(8,t10123),(9,t10124)])
theorem t4073_ok : checkTreeNode 12 85 6 [3,0,5,0,1,0,4,0,0,0,2] [] [] t4073 = true := by
  dsimp only [t4073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10118_ok,t10119_ok,t10120_ok,t10121_ok,t10122_ok,t10123_ok,t10124_ok]
  decide +kernel
def t4072 : CertTree := (.branch false t10111 [(2,t10112),(3,t10113),(5,t10114),(7,t10115),(8,t10116),(9,t10117)])
theorem t4072_ok : checkTreeNode 12 85 6 [3,5,0,0,1,0,4,0,0,0,2] [] [] t4072 = true := by
  dsimp only [t4072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10111_ok,t10112_ok,t10113_ok,t10114_ok,t10115_ok,t10116_ok,t10117_ok]
  decide +kernel
def t4071 : CertTree := (.dual 48 [(2,p 0xbaeb96839320c51e6962882),(1,p 0xbaeb9283911cc51a5922082),(2,p 0xbaeb9083911cc51a4922082),(3,p 0xbae890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t4071_ok : checkTreeNode 12 85 6 [3,0,0,0,1,0,4,0,0,0,2] [5] [] t4071 = true := by
  decide +kernel
def t4070 : CertTree := (.branch false t10103 [(1,t10104),(2,t10105),(3,t10106),(6,t10107),(7,t10108),(8,t10109),(9,t10110)])
theorem t4070_ok : checkTreeNode 12 85 6 [3,0,0,0,1,4,0,0,0,0,2] [] [] t4070 = true := by
  dsimp only [t4070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10103_ok,t10104_ok,t10105_ok,t10106_ok,t10107_ok,t10108_ok,t10109_ok,t10110_ok]
  decide +kernel
def t1381 : CertTree := (.branch false t4071 [(1,t4072),(2,t4073),(3,t4074),(5,t4075),(7,t4076),(8,t4077),(9,t4078)])
theorem t1381_ok : checkTreeNode 12 85 5 [3,0,0,0,1,0,4,0,0,0,2] [] [] t1381 = true := by
  dsimp only [t1381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4071_ok,t4072_ok,t4073_ok,t4074_ok,t4075_ok,t4076_ok,t4077_ok,t4078_ok]
  decide +kernel
def t1380 : CertTree := (.advance 4 6 t4070)
theorem t1380_ok : checkTreeNode 12 85 5 [3,0,0,0,1,4,0,0,0,0,2] [] [] t1380 = true := by
  dsimp only [t1380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4070_ok]
  decide +kernel
end Pure12L85
