import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t206745 : CertTree := (.conflictDup 2 5 7 10)
theorem t206745_ok : checkTreeNode 11 72 13 [3,6,8,10,1,0,4,12,2,5] [] [] t206745 = true := by
  decide +kernel
def t206744 : CertTree := (.conflictDup 0 3 4 7)
theorem t206744_ok : checkTreeNode 11 72 13 [3,6,8,10,1,12,4,0,2,5] [] [] t206744 = true := by
  decide +kernel
def t206743 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t206743_ok : checkTreeNode 11 72 13 [3,6,8,10,1,0,4,0,2,5] [12] [] t206743 = true := by
  decide +kernel
def t182107 : CertTree := (.branch false t206743 [(5,t206744),(7,t206745)])
theorem t182107_ok : checkTreeNode 11 72 12 [3,6,8,10,1,0,4,0,2,5] [] [] t182107 = true := by
  dsimp only [t182107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206743_ok,t206744_ok,t206745_ok]
  decide +kernel
def t148941 : CertTree := (.conflictDup 0 3 7 10)
theorem t148941_ok : checkTreeNode 11 72 11 [3,6,8,0,1,0,4,10,2,5] [] [] t148941 = true := by
  decide +kernel
def t148940 : CertTree := (.conflictDup 1 3 5 7)
theorem t148940_ok : checkTreeNode 11 72 11 [3,6,8,0,1,10,4,0,2,5] [] [] t148940 = true := by
  decide +kernel
def t148939 : CertTree := (.advance 3 5 t182107)
theorem t148939_ok : checkTreeNode 11 72 11 [3,6,8,10,1,0,4,0,2,5] [] [] t148939 = true := by
  dsimp only [t148939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182107_ok]
  decide +kernel
def t148938 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t148938_ok : checkTreeNode 11 72 11 [3,6,8,0,1,0,4,0,2,5] [10] [] t148938 = true := by
  decide +kernel
def t148937 : CertTree := (.conflictDup 0 3 6 8)
theorem t148937_ok : checkTreeNode 11 72 11 [3,5,6,0,1,0,4,10,2,7] [] [] t148937 = true := by
  decide +kernel
def t148936 : CertTree := (.conflictDup 0 3 5 7)
theorem t148936_ok : checkTreeNode 11 72 11 [3,5,6,0,1,10,4,0,2,7] [] [] t148936 = true := by
  decide +kernel
def t148935 : CertTree := (.conflictDup 1 3 3 5)
theorem t148935_ok : checkTreeNode 11 72 11 [3,5,6,10,1,0,4,0,2,7] [] [] t148935 = true := by
  decide +kernel
def t148934 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t148934_ok : checkTreeNode 11 72 11 [3,5,6,0,1,0,4,0,2,7] [10] [] t148934 = true := by
  decide +kernel
def t109740 : CertTree := (.conflictDup 0 2 7 9)
theorem t109740_ok : checkTreeNode 11 72 10 [3,8,6,0,1,0,4,9,2,5] [] [] t109740 = true := by
  decide +kernel
def t109739 : CertTree := (.conflictDup 1 3 4 7)
theorem t109739_ok : checkTreeNode 11 72 10 [3,8,6,0,1,9,4,0,2,5] [] [] t109739 = true := by
  decide +kernel
def t109738 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t109738_ok : checkTreeNode 11 72 10 [3,8,6,9,1,0,4,0,2,5] [] [] t109738 = true := by
  decide +kernel
def t109737 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109737_ok : checkTreeNode 11 72 10 [3,8,6,0,1,0,4,0,2,5] [9] [] t109737 = true := by
  decide +kernel
def t109736 : CertTree := (.branch false t148938 [(3,t148939),(5,t148940),(7,t148941)])
theorem t109736_ok : checkTreeNode 11 72 10 [3,6,8,0,1,0,4,0,2,5] [] [] t109736 = true := by
  dsimp only [t109736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148938_ok,t148939_ok,t148940_ok,t148941_ok]
  decide +kernel
def t109735 : CertTree := (.conflictDup 0 3 6 9)
theorem t109735_ok : checkTreeNode 11 72 10 [3,7,5,0,1,0,4,9,2,6] [] [] t109735 = true := by
  decide +kernel
def t109734 : CertTree := (.conflictDup 0 2 4 6)
theorem t109734_ok : checkTreeNode 11 72 10 [3,7,5,0,1,9,4,0,2,6] [] [] t109734 = true := by
  decide +kernel
def t109733 : CertTree := (.conflictDup 0 2 3 5)
theorem t109733_ok : checkTreeNode 11 72 10 [3,7,5,9,1,0,4,0,2,6] [] [] t109733 = true := by
  decide +kernel
def t109732 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109732_ok : checkTreeNode 11 72 10 [3,7,5,0,1,0,4,0,2,6] [9] [] t109732 = true := by
  decide +kernel
def t109731 : CertTree := (.branch false t148934 [(3,t148935),(5,t148936),(7,t148937)])
theorem t109731_ok : checkTreeNode 11 72 10 [3,5,6,0,1,0,4,0,2,7] [] [] t109731 = true := by
  dsimp only [t109731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148934_ok,t148935_ok,t148936_ok,t148937_ok]
  decide +kernel
def t70174 : CertTree := (.dual 16 [(1,p 0x992628d1883162882),(2,p 0x1a318a14840e1082),(1,p 0x1a318a14840a1082)] [])
theorem t70174_ok : checkTreeNode 11 72 9 [3,0,5,0,1,0,8,4,2,7] [] [] t70174 = true := by
  decide +kernel
def t70173 : CertTree := (.conflictDup 4 6 8 10)
theorem t70173_ok : checkTreeNode 11 72 9 [3,0,5,0,1,8,0,4,2,7] [] [] t70173 = true := by
  decide +kernel
def t70172 : CertTree := (.conflictDup 3 5 8 10)
theorem t70172_ok : checkTreeNode 11 72 9 [3,0,5,8,1,0,0,4,2,7] [] [] t70172 = true := by
  decide +kernel
def t70171 : CertTree := (.conflictDup 1 3 7 10)
theorem t70171_ok : checkTreeNode 11 72 9 [3,8,5,0,1,0,0,4,2,7] [] [] t70171 = true := by
  decide +kernel
def t70170 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t70170_ok : checkTreeNode 11 72 9 [3,0,5,0,1,0,0,4,2,7] [8] [] t70170 = true := by
  decide +kernel
def t70169 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70169_ok : checkTreeNode 11 72 9 [3,0,6,0,1,0,4,8,2,5] [] [] t70169 = true := by
  decide +kernel
def t70168 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t70168_ok : checkTreeNode 11 72 9 [3,0,6,0,1,8,4,0,2,5] [] [] t70168 = true := by
  decide +kernel
def t70167 : CertTree := (.dual 10004 [(455,p 0x2a520e4c9314398818c3162882),(681,p 0x1529071e398a1cc4162882),(228,p 0xa94838f1cc50e1882)] [])
theorem t70167_ok : checkTreeNode 11 72 9 [3,0,6,8,1,0,4,0,2,5] [] [] t70167 = true := by
  decide +kernel
def t70166 : CertTree := (.branch false t109737 [(3,t109738),(5,t109739),(7,t109740)])
theorem t70166_ok : checkTreeNode 11 72 9 [3,8,6,0,1,0,4,0,2,5] [] [] t70166 = true := by
  dsimp only [t70166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109737_ok,t109738_ok,t109739_ok,t109740_ok]
  decide +kernel
def t70165 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t70165_ok : checkTreeNode 11 72 9 [3,0,6,0,1,0,4,0,2,5] [8] [] t70165 = true := by
  decide +kernel
def t70164 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(1667,p 0x2908)] [])
theorem t70164_ok : checkTreeNode 11 72 9 [3,6,0,0,1,0,4,8,2,5] [] [] t70164 = true := by
  decide +kernel
def t70163 : CertTree := (.conflictDup 0 2 4 6)
theorem t70163_ok : checkTreeNode 11 72 9 [3,6,0,0,1,8,4,0,2,5] [] [] t70163 = true := by
  decide +kernel
def t70162 : CertTree := (.conflictDup 0 2 3 5)
theorem t70162_ok : checkTreeNode 11 72 9 [3,6,0,8,1,0,4,0,2,5] [] [] t70162 = true := by
  decide +kernel
def t70161 : CertTree := (.advance 0 2 t109736)
theorem t70161_ok : checkTreeNode 11 72 9 [3,6,8,0,1,0,4,0,2,5] [] [] t70161 = true := by
  dsimp only [t70161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109736_ok]
  decide +kernel
def t70160 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70160_ok : checkTreeNode 11 72 9 [3,6,0,0,1,0,4,0,2,5] [8] [] t70160 = true := by
  decide +kernel
def t70159 : CertTree := (.branch false t109732 [(3,t109733),(5,t109734),(7,t109735)])
theorem t70159_ok : checkTreeNode 11 72 9 [3,7,5,0,1,0,4,0,2,6] [] [] t70159 = true := by
  dsimp only [t70159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109732_ok,t109733_ok,t109734_ok,t109735_ok]
  decide +kernel
def t70158 : CertTree := (.advance 8 10 t109731)
theorem t70158_ok : checkTreeNode 11 72 9 [3,5,6,0,1,0,4,0,2,7] [] [] t70158 = true := by
  dsimp only [t70158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109731_ok]
  decide +kernel
def t38424 : CertTree := (.branch false t70170 [(1,t70171),(3,t70172),(5,t70173),(6,t70174)])
theorem t38424_ok : checkTreeNode 11 72 8 [3,0,5,0,1,0,0,4,2,7] [] [] t38424 = true := by
  dsimp only [t38424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70170_ok,t70171_ok,t70172_ok,t70173_ok,t70174_ok]
  decide +kernel
def t38423 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t38423_ok : checkTreeNode 11 72 8 [3,0,5,0,1,0,7,4,2,0] [] [] t38423 = true := by
  decide +kernel
def t38422 : CertTree := (.dual 10000 [(909,p 0x15294914a41524e612728d18831a2882),(1818,p 0xa5281084),(4546,p 0x5294)] [])
theorem t38422_ok : checkTreeNode 11 72 8 [3,0,5,0,1,7,0,4,2,0] [] [] t38422 = true := by
  decide +kernel
def t38421 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398818c3162882),(2,p 0xa94a48a520aa2398a18c4122082),(2,p 0x54a52452903cf18c50e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t38421_ok : checkTreeNode 11 72 8 [3,0,5,7,1,0,0,4,2,0] [] [] t38421 = true := by
  decide +kernel
def t38420 : CertTree := (.dual 16 [(1,p 0x15294914a4154c931468c41852082902),(2,p 0x15294914a4133463142908),(1,p 0x54a52452903463142908),(3,p 0x5294)] [])
theorem t38420_ok : checkTreeNode 11 72 8 [3,7,5,0,1,0,0,4,2,0] [] [] t38420 = true := by
  decide +kernel
def t38419 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t38419_ok : checkTreeNode 11 72 8 [3,0,5,0,1,0,0,4,2,0] [7] [] t38419 = true := by
  decide +kernel
def t38418 : CertTree := (.branch false t70165 [(1,t70166),(3,t70167),(5,t70168),(7,t70169)])
theorem t38418_ok : checkTreeNode 11 72 8 [3,0,6,0,1,0,4,0,2,5] [] [] t38418 = true := by
  dsimp only [t38418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70165_ok,t70166_ok,t70167_ok,t70168_ok,t70169_ok]
  decide +kernel
def t38417 : CertTree := (.branch false t70160 [(2,t70161),(3,t70162),(5,t70163),(7,t70164)])
theorem t38417_ok : checkTreeNode 11 72 8 [3,6,0,0,1,0,4,0,2,5] [] [] t38417 = true := by
  dsimp only [t38417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70160_ok,t70161_ok,t70162_ok,t70163_ok,t70164_ok]
  decide +kernel
def t38416 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t38416_ok : checkTreeNode 11 72 8 [3,0,5,0,1,0,4,7,2,6] [] [] t38416 = true := by
  decide +kernel
def t38415 : CertTree := (.conflictDup 4 6 8 10)
theorem t38415_ok : checkTreeNode 11 72 8 [3,0,5,0,1,7,4,0,2,6] [] [] t38415 = true := by
  decide +kernel
def t38414 : CertTree := (.conflictDup 3 5 8 10)
theorem t38414_ok : checkTreeNode 11 72 8 [3,0,5,7,1,0,4,0,2,6] [] [] t38414 = true := by
  decide +kernel
def t38413 : CertTree := (.advance 8 10 t70159)
theorem t38413_ok : checkTreeNode 11 72 8 [3,7,5,0,1,0,4,0,2,6] [] [] t38413 = true := by
  dsimp only [t38413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70159_ok]
  decide +kernel
def t38412 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t38412_ok : checkTreeNode 11 72 8 [3,0,5,0,1,0,4,0,2,6] [7] [] t38412 = true := by
  decide +kernel
def t38411 : CertTree := (.conflictDup 0 2 8 10)
theorem t38411_ok : checkTreeNode 11 72 8 [3,6,5,0,1,0,4,0,2,7] [] [] t38411 = true := by
  decide +kernel
def t38410 : CertTree := (.conflictDup 0 2 7 9)
theorem t38410_ok : checkTreeNode 11 72 8 [3,6,5,0,1,0,4,7,2,0] [] [] t38410 = true := by
  decide +kernel
def t38409 : CertTree := (.conflictDup 1 3 5 7)
theorem t38409_ok : checkTreeNode 11 72 8 [3,6,5,0,1,7,4,0,2,0] [] [] t38409 = true := by
  decide +kernel
def t38408 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t38408_ok : checkTreeNode 11 72 8 [3,6,5,7,1,0,4,0,2,0] [] [] t38408 = true := by
  decide +kernel
def t38407 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t38407_ok : checkTreeNode 11 72 8 [3,6,5,0,1,0,4,0,2,0] [7] [] t38407 = true := by
  decide +kernel
def t38406 : CertTree := (.advance 0 2 t70158)
theorem t38406_ok : checkTreeNode 11 72 8 [3,5,6,0,1,0,4,0,2,7] [] [] t38406 = true := by
  dsimp only [t38406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70158_ok]
  decide +kernel
def t38405 : CertTree := (.conflictDup 1 3 6 8)
theorem t38405_ok : checkTreeNode 11 72 8 [3,5,6,0,1,0,4,7,2,0] [] [] t38405 = true := by
  decide +kernel
def t38404 : CertTree := (.conflictDup 1 3 5 7)
theorem t38404_ok : checkTreeNode 11 72 8 [3,5,6,0,1,7,4,0,2,0] [] [] t38404 = true := by
  decide +kernel
def t38403 : CertTree := (.conflictDup 0 2 3 5)
theorem t38403_ok : checkTreeNode 11 72 8 [3,5,6,7,1,0,4,0,2,0] [] [] t38403 = true := by
  decide +kernel
def t38402 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t38402_ok : checkTreeNode 11 72 8 [3,5,6,0,1,0,4,0,2,0] [7] [] t38402 = true := by
  decide +kernel
def t18403 : CertTree := (.branch false t38419 [(1,t38420),(3,t38421),(5,t38422),(6,t38423),(9,t38424)])
theorem t18403_ok : checkTreeNode 11 72 7 [3,0,5,0,1,0,0,4,2,0] [] [] t18403 = true := by
  dsimp only [t18403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38419_ok,t38420_ok,t38421_ok,t38422_ok,t38423_ok,t38424_ok]
  decide +kernel
def t18402 : CertTree := (.dual 10001 [(1667,p 0xf1cc51658e1882),(1666,p 0xd18c51638a1082)] [])
theorem t18402_ok : checkTreeNode 11 72 7 [3,0,0,0,1,0,4,6,2,5] [] [] t18402 = true := by
  decide +kernel
def t18401 : CertTree := (.conflictDup 4 6 8 10)
theorem t18401_ok : checkTreeNode 11 72 7 [3,0,0,0,1,6,4,0,2,5] [] [] t18401 = true := by
  decide +kernel
def t18400 : CertTree := (.conflictDup 3 5 8 10)
theorem t18400_ok : checkTreeNode 11 72 7 [3,0,0,6,1,0,4,0,2,5] [] [] t18400 = true := by
  decide +kernel
def t18399 : CertTree := (.advance 8 10 t38418)
theorem t18399_ok : checkTreeNode 11 72 7 [3,0,6,0,1,0,4,0,2,5] [] [] t18399 = true := by
  dsimp only [t18399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38418_ok]
  decide +kernel
def t18398 : CertTree := (.advance 8 10 t38417)
theorem t18398_ok : checkTreeNode 11 72 7 [3,6,0,0,1,0,4,0,2,5] [] [] t18398 = true := by
  dsimp only [t18398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38417_ok]
  decide +kernel
def t18397 : CertTree := (.dual 30 [(1,p 0xa94839520c51e6962882),(2,p 0xa9483911cc51a5922082),(2,p 0x14840f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t18397_ok : checkTreeNode 11 72 7 [3,0,0,0,1,0,4,0,2,5] [6] [] t18397 = true := by
  decide +kernel
def t18396 : CertTree := (.branch false t38412 [(1,t38413),(3,t38414),(5,t38415),(7,t38416)])
theorem t18396_ok : checkTreeNode 11 72 7 [3,0,5,0,1,0,4,0,2,6] [] [] t18396 = true := by
  dsimp only [t18396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38412_ok,t38413_ok,t38414_ok,t38415_ok,t38416_ok]
  decide +kernel
def t18395 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t18395_ok : checkTreeNode 11 72 7 [3,0,5,0,1,0,4,6,2,0] [] [] t18395 = true := by
  decide +kernel
def t18394 : CertTree := (.dual 10003 [(270,p 0x1529492a520e290614828f18831a3082),(271,p 0x1529492a520e290614828f18831a2882),(270,p 0x1529492a520e250612828f18831a2882),(811,p 0x2a529221080a1082),(810,p 0xa5281084)] [])
theorem t18394_ok : checkTreeNode 11 72 7 [3,0,5,0,1,6,4,0,2,0] [] [] t18394 = true := by
  decide +kernel
def t18393 : CertTree := (.dual 9998 [(357,p 0x1529492a520e549314498818c3162882),(714,p 0xa94a495290722398a1cc4162882),(358,p 0x2a529221080a1082),(714,p 0xa5281084)] [])
theorem t18393_ok : checkTreeNode 11 72 7 [3,0,5,6,1,0,4,0,2,0] [] [] t18393 = true := by
  decide +kernel
def t18392 : CertTree := (.branch false t38407 [(3,t38408),(5,t38409),(7,t38410),(9,t38411)])
theorem t18392_ok : checkTreeNode 11 72 7 [3,6,5,0,1,0,4,0,2,0] [] [] t18392 = true := by
  dsimp only [t18392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38407_ok,t38408_ok,t38409_ok,t38410_ok,t38411_ok]
  decide +kernel
def t18391 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t18391_ok : checkTreeNode 11 72 7 [3,0,5,0,1,0,4,0,2,0] [6] [] t18391 = true := by
  decide +kernel
def t18390 : CertTree := (.conflictDup 0 2 8 10)
theorem t18390_ok : checkTreeNode 11 72 7 [3,5,0,0,1,0,4,0,2,6] [] [] t18390 = true := by
  decide +kernel
def t18389 : CertTree := (.conflictDup 0 2 7 9)
theorem t18389_ok : checkTreeNode 11 72 7 [3,5,0,0,1,0,4,6,2,0] [] [] t18389 = true := by
  decide +kernel
def t18388 : CertTree := (.dual 9998 [(769,p 0x1529492a520e290614828f34618830c2),(385,p 0xa94a48942018c6),(384,p 0x54a52418c6)] [])
theorem t18388_ok : checkTreeNode 11 72 7 [3,5,0,0,1,6,4,0,2,0] [] [] t18388 = true := by
  decide +kernel
def t18387 : CertTree := (.dual 9999 [(833,p 0x1529492a520e44831439882c518828c2),(278,p 0x1529492a4a0e3c731439882c518828c2),(833,p 0x2a529225081a318a),(278,p 0xa5284210),(3889,p 0x5294)] [])
theorem t18387_ok : checkTreeNode 11 72 7 [3,5,0,6,1,0,4,0,2,0] [] [] t18387 = true := by
  decide +kernel
def t18386 : CertTree := (.branch false t38402 [(3,t38403),(5,t38404),(7,t38405),(9,t38406)])
theorem t18386_ok : checkTreeNode 11 72 7 [3,5,6,0,1,0,4,0,2,0] [] [] t18386 = true := by
  dsimp only [t18386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38402_ok,t38403_ok,t38404_ok,t38405_ok,t38406_ok]
  decide +kernel
def t18385 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t18385_ok : checkTreeNode 11 72 7 [3,5,0,0,1,0,4,0,2,0] [6] [] t18385 = true := by
  decide +kernel
def t6673 : CertTree := (.dual 2 [(1,p 0x44d18c51638a1082),(1,p 0x18c6)] [])
theorem t6673_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,0,4,2,5] [] [] t6673 = true := by
  decide +kernel
def t6672 : CertTree := (.dual 10001 [(259,p 0x2a5292294814a39120c51a5922082),(689,p 0x2a5292294814a39120c51a58e1882),(259,p 0x2a5292294814a3911cc51a58e1882),(603,p 0x15294914a40f18c51638e1882),(1121,p 0x2a529229481638a1082)] [])
theorem t6672_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,5,4,2,0] [] [] t6672 = true := by
  decide +kernel
def t6671 : CertTree := (.conflictDup 4 6 7 9)
theorem t6671_ok : checkTreeNode 11 72 6 [3,0,0,0,1,5,0,4,2,0] [] [] t6671 = true := by
  decide +kernel
def t6670 : CertTree := (.conflictDup 3 5 7 9)
theorem t6670_ok : checkTreeNode 11 72 6 [3,0,0,5,1,0,0,4,2,0] [] [] t6670 = true := by
  decide +kernel
def t6669 : CertTree := (.advance 7 9 t18403)
theorem t6669_ok : checkTreeNode 11 72 6 [3,0,5,0,1,0,0,4,2,0] [] [] t6669 = true := by
  dsimp only [t6669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18403_ok]
  decide +kernel
def t6668 : CertTree := (.dual 10003 [(213,p 0x2a529229482a992628f34618828c2),(213,p 0x2a529229482a992628d2c518828c2),(212,p 0x2a529229482268c628b1c318818c2),(2553,p 0x15294914a41134631458e18c4)] [])
theorem t6668_ok : checkTreeNode 11 72 6 [3,5,0,0,1,0,0,4,2,0] [] [] t6668 = true := by
  decide +kernel
def t6667 : CertTree := (.dual 30 [(1,p 0x54a524529055520c51e6962882),(2,p 0x54a52452905511cc51a5922082),(2,p 0x54a52452903cf18c51638e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t6667_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,0,4,2,0] [5] [] t6667 = true := by
  decide +kernel
def t6666 : CertTree := (.branch false t18397 [(1,t18398),(2,t18399),(3,t18400),(5,t18401),(7,t18402)])
theorem t6666_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,4,0,2,5] [] [] t6666 = true := by
  dsimp only [t6666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18397_ok,t18398_ok,t18399_ok,t18400_ok,t18401_ok,t18402_ok]
  decide +kernel
def t6665 : CertTree := (.dual 10001 [(259,p 0x2a5292294814a39120c51a5922082),(689,p 0x2a5292294814a39120c51a58e1882),(259,p 0x2a5292294814a3911cc51a58e1882),(603,p 0x15294914a40f18c51638e1882),(1121,p 0x2a529229481638a1082)] [])
theorem t6665_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,4,5,2,0] [] [] t6665 = true := by
  decide +kernel
def t6664 : CertTree := (.dual 10003 [(448,p 0x2a529254a41c520c29051e79e3882),(385,p 0x2a529254a41c520c29051e58e1882),(525,p 0x1529491238e1082),(154,p 0x54a52438e1082),(525,p 0x1529490a1082),(2593,p 0x5294)] [])
theorem t6664_ok : checkTreeNode 11 72 6 [3,0,0,0,1,5,4,0,2,0] [] [] t6664 = true := by
  decide +kernel
def t6663 : CertTree := (.dual 10000 [(1111,p 0x2a529254a41c99062873105962882),(5556,p 0x5294)] [])
theorem t6663_ok : checkTreeNode 11 72 6 [3,0,0,5,1,0,4,0,2,0] [] [] t6663 = true := by
  decide +kernel
def t6662 : CertTree := (.branch false t18391 [(1,t18392),(3,t18393),(5,t18394),(7,t18395),(9,t18396)])
theorem t6662_ok : checkTreeNode 11 72 6 [3,0,5,0,1,0,4,0,2,0] [] [] t6662 = true := by
  dsimp only [t6662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18391_ok,t18392_ok,t18393_ok,t18394_ok,t18395_ok,t18396_ok]
  decide +kernel
def t6661 : CertTree := (.branch false t18385 [(2,t18386),(3,t18387),(5,t18388),(7,t18389),(9,t18390)])
theorem t6661_ok : checkTreeNode 11 72 6 [3,5,0,0,1,0,4,0,2,0] [] [] t6661 = true := by
  dsimp only [t6661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18385_ok,t18386_ok,t18387_ok,t18388_ok,t18389_ok,t18390_ok]
  decide +kernel
def t6660 : CertTree := (.dual 30 [(1,p 0x54a524a94839520c51e6962882),(2,p 0x54a524a9483911cc51a5922082),(2,p 0x15294914840f18c51638e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t6660_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,4,0,2,0] [5] [] t6660 = true := by
  decide +kernel
def t1891 : CertTree := (.branch false t6667 [(1,t6668),(2,t6669),(3,t6670),(5,t6671),(6,t6672),(9,t6673)])
theorem t1891_ok : checkTreeNode 11 72 5 [3,0,0,0,1,0,0,4,2,0] [] [] t1891 = true := by
  dsimp only [t1891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6667_ok,t6668_ok,t6669_ok,t6670_ok,t6671_ok,t6672_ok,t6673_ok]
  decide +kernel
def t1890 : CertTree := (.branch false t6660 [(1,t6661),(2,t6662),(3,t6663),(5,t6664),(7,t6665),(9,t6666)])
theorem t1890_ok : checkTreeNode 11 72 5 [3,0,0,0,1,0,4,0,2,0] [] [] t1890 = true := by
  dsimp only [t1890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6660_ok,t6661_ok,t6662_ok,t6663_ok,t6664_ok,t6665_ok,t6666_ok]
  decide +kernel
end Pure11L72
