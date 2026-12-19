import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230496 : CertTree := (.conflictDup 1 5 7 9)
theorem t230496_ok : checkTreeNode 11 72 19 [5,1,8,12,4,11,2,18,7,3] [] [] t230496 = true := by
  decide +kernel
def t230495 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230495_ok : checkTreeNode 11 72 19 [5,1,8,12,4,11,2,0,7,3] [18] [] t230495 = true := by
  decide +kernel
def t230174 : CertTree := (.branch false t230495 [(7,t230496)])
theorem t230174_ok : checkTreeNode 11 72 18 [5,1,8,12,4,11,2,0,7,3] [] [] t230174 = true := by
  dsimp only [t230174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230495_ok,t230496_ok]
  decide +kernel
def t229475 : CertTree := (.advance 4 7 t230174)
theorem t229475_ok : checkTreeNode 11 72 17 [5,1,8,12,4,11,2,0,7,3] [] [] t229475 = true := by
  dsimp only [t229475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230174_ok]
  decide +kernel
def t227644 : CertTree := (.conflictDup 2 5 7 10)
theorem t227644_ok : checkTreeNode 11 72 16 [6,1,10,9,4,12,2,15,5,3] [] [] t227644 = true := by
  decide +kernel
def t227643 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227643_ok : checkTreeNode 11 72 16 [6,1,10,9,4,12,2,0,5,3] [15] [] t227643 = true := by
  decide +kernel
def t227642 : CertTree := (.advance 3 5 t229475)
theorem t227642_ok : checkTreeNode 11 72 16 [5,1,8,12,4,11,2,0,7,3] [] [] t227642 = true := by
  dsimp only [t227642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229475_ok]
  decide +kernel
def t224242 : CertTree := (.branch false t227643 [(7,t227644)])
theorem t224242_ok : checkTreeNode 11 72 15 [6,1,10,9,4,12,2,0,5,3] [] [] t224242 = true := by
  dsimp only [t224242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227643_ok,t227644_ok]
  decide +kernel
def t224241 : CertTree := (.conflictDup 3 6 7 9)
theorem t224241_ok : checkTreeNode 11 72 15 [5,1,0,8,4,9,2,14,7,3] [] [] t224241 = true := by
  decide +kernel
def t224240 : CertTree := (.conflictDup 1 3 4 7)
theorem t224240_ok : checkTreeNode 11 72 15 [5,1,14,8,4,9,2,0,7,3] [] [] t224240 = true := by
  decide +kernel
def t224239 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t224239_ok : checkTreeNode 11 72 15 [5,1,0,8,4,9,2,0,7,3] [14] [] t224239 = true := by
  decide +kernel
def t224238 : CertTree := (.advance 4 6 t227642)
theorem t224238_ok : checkTreeNode 11 72 15 [5,1,8,12,4,11,2,0,7,3] [] [] t224238 = true := by
  dsimp only [t224238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227642_ok]
  decide +kernel
def t216331 : CertTree := (.advance 5 7 t224242)
theorem t216331_ok : checkTreeNode 11 72 14 [6,1,10,9,4,12,2,0,5,3] [] [] t216331 = true := by
  dsimp only [t216331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224242_ok]
  decide +kernel
def t216330 : CertTree := (.conflictDup 4 7 7 10)
theorem t216330_ok : checkTreeNode 11 72 14 [5,1,0,8,4,13,2,9,7,3] [] [] t216330 = true := by
  decide +kernel
def t216329 : CertTree := (.conflictDup 0 3 7 10)
theorem t216329_ok : checkTreeNode 11 72 14 [5,1,13,8,4,0,2,9,7,3] [] [] t216329 = true := by
  decide +kernel
def t216328 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216328_ok : checkTreeNode 11 72 14 [5,1,0,8,4,0,2,9,7,3] [13] [] t216328 = true := by
  decide +kernel
def t216327 : CertTree := (.branch false t224239 [(2,t224240),(7,t224241)])
theorem t216327_ok : checkTreeNode 11 72 14 [5,1,0,8,4,9,2,0,7,3] [] [] t216327 = true := by
  dsimp only [t216327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224239_ok,t224240_ok,t224241_ok]
  decide +kernel
def t216326 : CertTree := (.advance 0 3 t224238)
theorem t216326_ok : checkTreeNode 11 72 14 [5,1,8,12,4,11,2,0,7,3] [] [] t216326 = true := by
  dsimp only [t216326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224238_ok]
  decide +kernel
def t216325 : CertTree := (.conflictDup 4 6 7 9)
theorem t216325_ok : checkTreeNode 11 72 14 [5,1,0,7,4,13,2,8,9,3] [] [] t216325 = true := by
  decide +kernel
def t216324 : CertTree := (.conflictDup 2 4 7 10)
theorem t216324_ok : checkTreeNode 11 72 14 [5,1,13,7,4,0,2,8,9,3] [] [] t216324 = true := by
  decide +kernel
def t216323 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216323_ok : checkTreeNode 11 72 14 [5,1,0,7,4,0,2,8,9,3] [13] [] t216323 = true := by
  decide +kernel
def t200061 : CertTree := (.conflictDup 3 5 6 8)
theorem t200061_ok : checkTreeNode 11 72 13 [6,1,0,10,4,9,2,12,5,3] [] [] t200061 = true := by
  decide +kernel
def t200060 : CertTree := (.conflictDup 1 3 4 6)
theorem t200060_ok : checkTreeNode 11 72 13 [6,1,12,10,4,9,2,0,5,3] [] [] t200060 = true := by
  decide +kernel
def t200059 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200059_ok : checkTreeNode 11 72 13 [6,1,0,10,4,9,2,0,5,3] [12] [] t200059 = true := by
  decide +kernel
def t200058 : CertTree := (.conflictDup 1 4 7 10)
theorem t200058_ok : checkTreeNode 11 72 13 [6,1,10,9,4,0,2,12,5,3] [] [] t200058 = true := by
  decide +kernel
def t200057 : CertTree := (.advance 3 5 t216331)
theorem t200057_ok : checkTreeNode 11 72 13 [6,1,10,9,4,12,2,0,5,3] [] [] t200057 = true := by
  dsimp only [t200057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216331_ok]
  decide +kernel
def t200056 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200056_ok : checkTreeNode 11 72 13 [6,1,10,9,4,0,2,0,5,3] [12] [] t200056 = true := by
  decide +kernel
def t200055 : CertTree := (.conflictDup 4 7 7 9)
theorem t200055_ok : checkTreeNode 11 72 13 [6,1,9,0,4,11,2,12,5,3] [] [] t200055 = true := by
  decide +kernel
def t200054 : CertTree := (.conflictDup 0 3 3 5)
theorem t200054_ok : checkTreeNode 11 72 13 [6,1,9,12,4,11,2,0,5,3] [] [] t200054 = true := by
  decide +kernel
def t200053 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t200053_ok : checkTreeNode 11 72 13 [6,1,9,0,4,11,2,0,5,3] [12] [] t200053 = true := by
  decide +kernel
def t200052 : CertTree := (.conflictDup 2 4 7 10)
theorem t200052_ok : checkTreeNode 11 72 13 [6,1,9,11,4,0,2,12,5,3] [] [] t200052 = true := by
  decide +kernel
def t200051 : CertTree := (.conflictDup 0 3 4 6)
theorem t200051_ok : checkTreeNode 11 72 13 [6,1,9,11,4,12,2,0,5,3] [] [] t200051 = true := by
  decide +kernel
def t200050 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200050_ok : checkTreeNode 11 72 13 [6,1,9,11,4,0,2,0,5,3] [12] [] t200050 = true := by
  decide +kernel
def t200049 : CertTree := (.conflictDup 0 3 6 8)
theorem t200049_ok : checkTreeNode 11 72 13 [8,1,5,0,4,11,2,12,7,3] [] [] t200049 = true := by
  decide +kernel
def t200048 : CertTree := (.conflictDup 2 4 4 7)
theorem t200048_ok : checkTreeNode 11 72 13 [8,1,5,12,4,11,2,0,7,3] [] [] t200048 = true := by
  decide +kernel
def t200047 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t200047_ok : checkTreeNode 11 72 13 [8,1,5,0,4,11,2,0,7,3] [12] [] t200047 = true := by
  decide +kernel
def t200046 : CertTree := (.branch false t216328 [(2,t216329),(5,t216330)])
theorem t200046_ok : checkTreeNode 11 72 13 [5,1,0,8,4,0,2,9,7,3] [] [] t200046 = true := by
  dsimp only [t200046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216328_ok,t216329_ok,t216330_ok]
  decide +kernel
def t200045 : CertTree := (.advance 4 6 t216327)
theorem t200045_ok : checkTreeNode 11 72 13 [5,1,0,8,4,9,2,0,7,3] [] [] t200045 = true := by
  dsimp only [t200045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216327_ok]
  decide +kernel
def t200044 : CertTree := (.conflictDup 4 7 7 9)
theorem t200044_ok : checkTreeNode 11 72 13 [5,1,8,0,4,12,2,11,7,3] [] [] t200044 = true := by
  decide +kernel
def t200043 : CertTree := (.conflictDup 1 4 7 10)
theorem t200043_ok : checkTreeNode 11 72 13 [5,1,8,12,4,0,2,11,7,3] [] [] t200043 = true := by
  decide +kernel
def t200042 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t200042_ok : checkTreeNode 11 72 13 [5,1,8,0,4,0,2,11,7,3] [12] [] t200042 = true := by
  decide +kernel
def t200041 : CertTree := (.conflictDup 0 3 6 8)
theorem t200041_ok : checkTreeNode 11 72 13 [5,1,8,0,4,11,2,12,7,3] [] [] t200041 = true := by
  decide +kernel
def t200040 : CertTree := (.advance 5 7 t216326)
theorem t200040_ok : checkTreeNode 11 72 13 [5,1,8,12,4,11,2,0,7,3] [] [] t200040 = true := by
  dsimp only [t200040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216326_ok]
  decide +kernel
def t200039 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t200039_ok : checkTreeNode 11 72 13 [5,1,8,0,4,11,2,0,7,3] [12] [] t200039 = true := by
  decide +kernel
def t200038 : CertTree := (.conflictDup 2 4 7 9)
theorem t200038_ok : checkTreeNode 11 72 13 [5,1,8,11,4,0,2,12,7,3] [] [] t200038 = true := by
  decide +kernel
def t200037 : CertTree := (.conflictDup 0 3 5 7)
theorem t200037_ok : checkTreeNode 11 72 13 [5,1,8,11,4,12,2,0,7,3] [] [] t200037 = true := by
  decide +kernel
def t200036 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200036_ok : checkTreeNode 11 72 13 [5,1,8,11,4,0,2,0,7,3] [12] [] t200036 = true := by
  decide +kernel
def t200035 : CertTree := (.conflictDup 4 7 7 10)
theorem t200035_ok : checkTreeNode 11 72 13 [5,1,0,10,4,12,2,7,8,3] [] [] t200035 = true := by
  decide +kernel
def t200034 : CertTree := (.conflictDup 0 3 7 10)
theorem t200034_ok : checkTreeNode 11 72 13 [5,1,12,10,4,0,2,7,8,3] [] [] t200034 = true := by
  decide +kernel
def t200033 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t200033_ok : checkTreeNode 11 72 13 [5,1,0,10,4,0,2,7,8,3] [12] [] t200033 = true := by
  decide +kernel
def t200032 : CertTree := (.branch false t216323 [(2,t216324),(5,t216325)])
theorem t200032_ok : checkTreeNode 11 72 13 [5,1,0,7,4,0,2,8,9,3] [] [] t200032 = true := by
  dsimp only [t200032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216323_ok,t216324_ok,t216325_ok]
  decide +kernel
def t172953 : CertTree := (.branch false t200059 [(2,t200060),(7,t200061)])
theorem t172953_ok : checkTreeNode 11 72 12 [6,1,0,10,4,9,2,0,5,3] [] [] t172953 = true := by
  dsimp only [t172953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200059_ok,t200060_ok,t200061_ok]
  decide +kernel
def t172952 : CertTree := (.conflictDup 4 6 7 9)
theorem t172952_ok : checkTreeNode 11 72 12 [6,1,0,9,4,11,2,10,5,3] [] [] t172952 = true := by
  decide +kernel
def t172951 : CertTree := (.conflictDup 0 3 7 10)
theorem t172951_ok : checkTreeNode 11 72 12 [6,1,11,9,4,0,2,10,5,3] [] [] t172951 = true := by
  decide +kernel
def t172950 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172950_ok : checkTreeNode 11 72 12 [6,1,0,9,4,0,2,10,5,3] [11] [] t172950 = true := by
  decide +kernel
def t172949 : CertTree := (.conflictDup 4 7 7 9)
theorem t172949_ok : checkTreeNode 11 72 12 [6,1,0,9,4,10,2,11,5,3] [] [] t172949 = true := by
  decide +kernel
def t172948 : CertTree := (.conflictDup 1 3 5 7)
theorem t172948_ok : checkTreeNode 11 72 12 [6,1,11,9,4,10,2,0,5,3] [] [] t172948 = true := by
  decide +kernel
def t172947 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172947_ok : checkTreeNode 11 72 12 [6,1,0,9,4,10,2,0,5,3] [11] [] t172947 = true := by
  decide +kernel
def t172946 : CertTree := (.branch false t200056 [(5,t200057),(7,t200058)])
theorem t172946_ok : checkTreeNode 11 72 12 [6,1,10,9,4,0,2,0,5,3] [] [] t172946 = true := by
  dsimp only [t172946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200056_ok,t200057_ok,t200058_ok]
  decide +kernel
def t172945 : CertTree := (.conflictDup 0 3 7 9)
theorem t172945_ok : checkTreeNode 11 72 12 [6,1,9,0,4,0,2,11,5,3] [] [] t172945 = true := by
  decide +kernel
def t172944 : CertTree := (.branch false t200053 [(3,t200054),(7,t200055)])
theorem t172944_ok : checkTreeNode 11 72 12 [6,1,9,0,4,11,2,0,5,3] [] [] t172944 = true := by
  dsimp only [t172944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200053_ok,t200054_ok,t200055_ok]
  decide +kernel
def t172943 : CertTree := (.branch false t200050 [(5,t200051),(7,t200052)])
theorem t172943_ok : checkTreeNode 11 72 12 [6,1,9,11,4,0,2,0,5,3] [] [] t172943 = true := by
  dsimp only [t172943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200050_ok,t200051_ok,t200052_ok]
  decide +kernel
def t172942 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t172942_ok : checkTreeNode 11 72 12 [6,1,9,0,4,0,2,0,5,3] [11] [] t172942 = true := by
  decide +kernel
def t172941 : CertTree := (.dual 6 [(1,p 0x1e398a2c520c2904)] [])
theorem t172941_ok : checkTreeNode 11 72 12 [8,1,5,0,4,0,2,11,7,3] [] [] t172941 = true := by
  decide +kernel
def t172940 : CertTree := (.branch false t200047 [(3,t200048),(7,t200049)])
theorem t172940_ok : checkTreeNode 11 72 12 [8,1,5,0,4,11,2,0,7,3] [] [] t172940 = true := by
  dsimp only [t172940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200047_ok,t200048_ok,t200049_ok]
  decide +kernel
def t172939 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t172939_ok : checkTreeNode 11 72 12 [8,1,5,11,4,0,2,0,7,3] [] [] t172939 = true := by
  decide +kernel
def t172938 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t172938_ok : checkTreeNode 11 72 12 [8,1,5,0,4,0,2,0,7,3] [11] [] t172938 = true := by
  decide +kernel
def t172937 : CertTree := (.advance 3 5 t200046)
theorem t172937_ok : checkTreeNode 11 72 12 [5,1,0,8,4,0,2,9,7,3] [] [] t172937 = true := by
  dsimp only [t172937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200046_ok]
  decide +kernel
def t172936 : CertTree := (.advance 3 5 t200045)
theorem t172936_ok : checkTreeNode 11 72 12 [5,1,0,8,4,9,2,0,7,3] [] [] t172936 = true := by
  dsimp only [t172936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200045_ok]
  decide +kernel
def t172935 : CertTree := (.branch false t200042 [(3,t200043),(5,t200044)])
theorem t172935_ok : checkTreeNode 11 72 12 [5,1,8,0,4,0,2,11,7,3] [] [] t172935 = true := by
  dsimp only [t172935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200042_ok,t200043_ok,t200044_ok]
  decide +kernel
def t172934 : CertTree := (.branch false t200039 [(3,t200040),(7,t200041)])
theorem t172934_ok : checkTreeNode 11 72 12 [5,1,8,0,4,11,2,0,7,3] [] [] t172934 = true := by
  dsimp only [t172934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200039_ok,t200040_ok,t200041_ok]
  decide +kernel
def t172933 : CertTree := (.branch false t200036 [(5,t200037),(7,t200038)])
theorem t172933_ok : checkTreeNode 11 72 12 [5,1,8,11,4,0,2,0,7,3] [] [] t172933 = true := by
  dsimp only [t172933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200036_ok,t200037_ok,t200038_ok]
  decide +kernel
def t172932 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t172932_ok : checkTreeNode 11 72 12 [5,1,8,0,4,0,2,0,7,3] [11] [] t172932 = true := by
  decide +kernel
def t172931 : CertTree := (.branch false t200033 [(2,t200034),(5,t200035)])
theorem t172931_ok : checkTreeNode 11 72 12 [5,1,0,10,4,0,2,7,8,3] [] [] t172931 = true := by
  dsimp only [t172931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200033_ok,t200034_ok,t200035_ok]
  decide +kernel
def t172930 : CertTree := (.conflictDup 5 7 8 10)
theorem t172930_ok : checkTreeNode 11 72 12 [5,1,0,8,4,11,2,7,10,3] [] [] t172930 = true := by
  decide +kernel
def t172929 : CertTree := (.conflictDup 1 4 7 10)
theorem t172929_ok : checkTreeNode 11 72 12 [5,1,11,8,4,0,2,7,10,3] [] [] t172929 = true := by
  decide +kernel
def t172928 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172928_ok : checkTreeNode 11 72 12 [5,1,0,8,4,0,2,7,10,3] [11] [] t172928 = true := by
  decide +kernel
def t172927 : CertTree := (.advance 8 10 t200032)
theorem t172927_ok : checkTreeNode 11 72 12 [5,1,0,7,4,0,2,8,9,3] [] [] t172927 = true := by
  dsimp only [t172927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200032_ok]
  decide +kernel
def t137947 : CertTree := (.conflictDup 4 6 7 9)
theorem t137947_ok : checkTreeNode 11 72 11 [6,1,0,0,4,10,2,9,5,3] [] [] t137947 = true := by
  decide +kernel
def t137946 : CertTree := (.conflictDup 3 5 7 9)
theorem t137946_ok : checkTreeNode 11 72 11 [6,1,0,10,4,0,2,9,5,3] [] [] t137946 = true := by
  decide +kernel
def t137945 : CertTree := (.conflictDup 0 3 7 10)
theorem t137945_ok : checkTreeNode 11 72 11 [6,1,10,0,4,0,2,9,5,3] [] [] t137945 = true := by
  decide +kernel
def t137944 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t137944_ok : checkTreeNode 11 72 11 [6,1,0,0,4,0,2,9,5,3] [10] [] t137944 = true := by
  decide +kernel
def t137943 : CertTree := (.conflictDup 4 7 7 9)
theorem t137943_ok : checkTreeNode 11 72 11 [6,1,0,0,4,9,2,10,5,3] [] [] t137943 = true := by
  decide +kernel
def t137942 : CertTree := (.advance 5 7 t172953)
theorem t137942_ok : checkTreeNode 11 72 11 [6,1,0,10,4,9,2,0,5,3] [] [] t137942 = true := by
  dsimp only [t137942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172953_ok]
  decide +kernel
def t137941 : CertTree := (.conflictDup 1 3 5 7)
theorem t137941_ok : checkTreeNode 11 72 11 [6,1,10,0,4,9,2,0,5,3] [] [] t137941 = true := by
  decide +kernel
def t137940 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t137940_ok : checkTreeNode 11 72 11 [6,1,0,0,4,9,2,0,5,3] [10] [] t137940 = true := by
  decide +kernel
def t137939 : CertTree := (.branch false t172950 [(2,t172951),(5,t172952)])
theorem t137939_ok : checkTreeNode 11 72 11 [6,1,0,9,4,0,2,10,5,3] [] [] t137939 = true := by
  dsimp only [t137939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172950_ok,t172951_ok,t172952_ok]
  decide +kernel
def t137938 : CertTree := (.branch false t172947 [(2,t172948),(7,t172949)])
theorem t137938_ok : checkTreeNode 11 72 11 [6,1,0,9,4,10,2,0,5,3] [] [] t137938 = true := by
  dsimp only [t137938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172947_ok,t172948_ok,t172949_ok]
  decide +kernel
def t137937 : CertTree := (.advance 1 3 t172946)
theorem t137937_ok : checkTreeNode 11 72 11 [6,1,10,9,4,0,2,0,5,3] [] [] t137937 = true := by
  dsimp only [t137937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172946_ok]
  decide +kernel
def t137936 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t137936_ok : checkTreeNode 11 72 11 [6,1,0,9,4,0,2,0,5,3] [10] [] t137936 = true := by
  decide +kernel
def t137935 : CertTree := (.branch false t172942 [(3,t172943),(5,t172944),(7,t172945)])
theorem t137935_ok : checkTreeNode 11 72 11 [6,1,9,0,4,0,2,0,5,3] [] [] t137935 = true := by
  dsimp only [t137935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172942_ok,t172943_ok,t172944_ok,t172945_ok]
  decide +kernel
def t137934 : CertTree := (.branch false t172938 [(3,t172939),(5,t172940),(7,t172941)])
theorem t137934_ok : checkTreeNode 11 72 11 [8,1,5,0,4,0,2,0,7,3] [] [] t137934 = true := by
  dsimp only [t137934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172938_ok,t172939_ok,t172940_ok,t172941_ok]
  decide +kernel
def t137933 : CertTree := (.conflictDup 6 8 8 10)
theorem t137933_ok : checkTreeNode 11 72 11 [7,1,5,0,4,0,2,10,9,3] [] [] t137933 = true := by
  decide +kernel
def t137932 : CertTree := (.conflictDup 5 7 8 10)
theorem t137932_ok : checkTreeNode 11 72 11 [7,1,5,0,4,10,2,0,9,3] [] [] t137932 = true := by
  decide +kernel
def t137931 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t137931_ok : checkTreeNode 11 72 11 [7,1,5,10,4,0,2,0,9,3] [] [] t137931 = true := by
  decide +kernel
def t137930 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t137930_ok : checkTreeNode 11 72 11 [7,1,5,0,4,0,2,0,9,3] [10] [] t137930 = true := by
  decide +kernel
def t137929 : CertTree := (.advance 6 8 t172937)
theorem t137929_ok : checkTreeNode 11 72 11 [5,1,0,8,4,0,2,9,7,3] [] [] t137929 = true := by
  dsimp only [t137929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172937_ok]
  decide +kernel
def t137928 : CertTree := (.advance 5 7 t172936)
theorem t137928_ok : checkTreeNode 11 72 11 [5,1,0,8,4,9,2,0,7,3] [] [] t137928 = true := by
  dsimp only [t137928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172936_ok]
  decide +kernel
def t137927 : CertTree := (.branch false t172932 [(3,t172933),(5,t172934),(7,t172935)])
theorem t137927_ok : checkTreeNode 11 72 11 [5,1,8,0,4,0,2,0,7,3] [] [] t137927 = true := by
  dsimp only [t137927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172932_ok,t172933_ok,t172934_ok,t172935_ok]
  decide +kernel
def t137926 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t137926_ok : checkTreeNode 11 72 11 [5,1,0,0,4,10,2,7,8,3] [] [] t137926 = true := by
  decide +kernel
def t137925 : CertTree := (.advance 8 10 t172931)
theorem t137925_ok : checkTreeNode 11 72 11 [5,1,0,10,4,0,2,7,8,3] [] [] t137925 = true := by
  dsimp only [t137925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172931_ok]
  decide +kernel
def t137924 : CertTree := (.conflictDup 1 3 8 10)
theorem t137924_ok : checkTreeNode 11 72 11 [5,1,10,0,4,0,2,7,8,3] [] [] t137924 = true := by
  decide +kernel
def t137923 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t137923_ok : checkTreeNode 11 72 11 [5,1,0,0,4,0,2,7,8,3] [10] [] t137923 = true := by
  decide +kernel
def t137922 : CertTree := (.branch false t172928 [(2,t172929),(5,t172930)])
theorem t137922_ok : checkTreeNode 11 72 11 [5,1,0,8,4,0,2,7,10,3] [] [] t137922 = true := by
  dsimp only [t137922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172928_ok,t172929_ok,t172930_ok]
  decide +kernel
def t137921 : CertTree := (.conflictDup 3 5 5 7)
theorem t137921_ok : checkTreeNode 11 72 11 [5,1,0,8,4,10,2,7,0,3] [] [] t137921 = true := by
  decide +kernel
def t137920 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e4483143988),(1111,p 0x2a5250292722398a)] [])
theorem t137920_ok : checkTreeNode 11 72 11 [5,1,10,8,4,0,2,7,0,3] [] [] t137920 = true := by
  decide +kernel
def t137919 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t137919_ok : checkTreeNode 11 72 11 [5,1,0,8,4,0,2,7,0,3] [10] [] t137919 = true := by
  decide +kernel
def t137918 : CertTree := (.advance 3 5 t172927)
theorem t137918_ok : checkTreeNode 11 72 11 [5,1,0,7,4,0,2,8,9,3] [] [] t137918 = true := by
  dsimp only [t137918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172927_ok]
  decide +kernel
def t137917 : CertTree := (.conflictDup 6 8 8 10)
theorem t137917_ok : checkTreeNode 11 72 11 [5,1,7,0,4,0,2,10,9,3] [] [] t137917 = true := by
  decide +kernel
def t137916 : CertTree := (.conflictDup 5 7 8 10)
theorem t137916_ok : checkTreeNode 11 72 11 [5,1,7,0,4,10,2,0,9,3] [] [] t137916 = true := by
  decide +kernel
def t137915 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t137915_ok : checkTreeNode 11 72 11 [5,1,7,10,4,0,2,0,9,3] [] [] t137915 = true := by
  decide +kernel
def t137914 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t137914_ok : checkTreeNode 11 72 11 [5,1,7,0,4,0,2,0,9,3] [10] [] t137914 = true := by
  decide +kernel
def t137913 : CertTree := (.conflictDup 0 3 8 10)
theorem t137913_ok : checkTreeNode 11 72 11 [5,1,7,0,4,0,2,9,10,3] [] [] t137913 = true := by
  decide +kernel
def t137912 : CertTree := (.dual 10005 [(417,p 0x2a5250292714930a49488e41872083902),(2916,p 0xa4a42108)] [])
theorem t137912_ok : checkTreeNode 11 72 11 [5,1,7,0,4,10,2,9,0,3] [] [] t137912 = true := by
  decide +kernel
def t137911 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t137911_ok : checkTreeNode 11 72 11 [5,1,7,10,4,0,2,9,0,3] [] [] t137911 = true := by
  decide +kernel
def t137910 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t137910_ok : checkTreeNode 11 72 11 [5,1,7,0,4,0,2,9,0,3] [10] [] t137910 = true := by
  decide +kernel
def t99062 : CertTree := (.branch false t137944 [(2,t137945),(3,t137946),(5,t137947)])
theorem t99062_ok : checkTreeNode 11 72 10 [6,1,0,0,4,0,2,9,5,3] [] [] t99062 = true := by
  dsimp only [t99062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137944_ok,t137945_ok,t137946_ok,t137947_ok]
  decide +kernel
def t99061 : CertTree := (.branch false t137940 [(2,t137941),(3,t137942),(7,t137943)])
theorem t99061_ok : checkTreeNode 11 72 10 [6,1,0,0,4,9,2,0,5,3] [] [] t99061 = true := by
  dsimp only [t99061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137940_ok,t137941_ok,t137942_ok,t137943_ok]
  decide +kernel
def t99060 : CertTree := (.branch false t137936 [(2,t137937),(5,t137938),(7,t137939)])
theorem t99060_ok : checkTreeNode 11 72 10 [6,1,0,9,4,0,2,0,5,3] [] [] t99060 = true := by
  dsimp only [t99060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137936_ok,t137937_ok,t137938_ok,t137939_ok]
  decide +kernel
def t99059 : CertTree := (.advance 1 3 t137935)
theorem t99059_ok : checkTreeNode 11 72 10 [6,1,9,0,4,0,2,0,5,3] [] [] t99059 = true := by
  dsimp only [t99059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137935_ok]
  decide +kernel
def t99058 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t99058_ok : checkTreeNode 11 72 10 [6,1,0,0,4,0,2,0,5,3] [9] [] t99058 = true := by
  decide +kernel
def t99057 : CertTree := (.advance 8 10 t137934)
theorem t99057_ok : checkTreeNode 11 72 10 [8,1,5,0,4,0,2,0,7,3] [] [] t99057 = true := by
  dsimp only [t99057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137934_ok]
  decide +kernel
def t99056 : CertTree := (.branch false t137930 [(3,t137931),(5,t137932),(7,t137933)])
theorem t99056_ok : checkTreeNode 11 72 10 [7,1,5,0,4,0,2,0,9,3] [] [] t99056 = true := by
  dsimp only [t99056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137930_ok,t137931_ok,t137932_ok,t137933_ok]
  decide +kernel
def t99055 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a2c520c2904)] [])
theorem t99055_ok : checkTreeNode 11 72 10 [7,1,5,0,4,0,2,9,0,3] [] [] t99055 = true := by
  decide +kernel
def t99054 : CertTree := (.conflictDup 0 3 4 6)
theorem t99054_ok : checkTreeNode 11 72 10 [7,1,5,0,4,9,2,0,0,3] [] [] t99054 = true := by
  decide +kernel
def t99053 : CertTree := (.conflictDup 0 3 3 5)
theorem t99053_ok : checkTreeNode 11 72 10 [7,1,5,9,4,0,2,0,0,3] [] [] t99053 = true := by
  decide +kernel
def t99052 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t99052_ok : checkTreeNode 11 72 10 [7,1,5,0,4,0,2,0,0,3] [9] [] t99052 = true := by
  decide +kernel
def t99051 : CertTree := (.advance 8 10 t137929)
theorem t99051_ok : checkTreeNode 11 72 10 [5,1,0,8,4,0,2,9,7,3] [] [] t99051 = true := by
  dsimp only [t99051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137929_ok]
  decide +kernel
def t99050 : CertTree := (.advance 8 10 t137928)
theorem t99050_ok : checkTreeNode 11 72 10 [5,1,0,8,4,9,2,0,7,3] [] [] t99050 = true := by
  dsimp only [t99050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137928_ok]
  decide +kernel
def t99049 : CertTree := (.conflictDup 1 3 8 10)
theorem t99049_ok : checkTreeNode 11 72 10 [5,1,9,8,4,0,2,0,7,3] [] [] t99049 = true := by
  decide +kernel
def t99048 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t99048_ok : checkTreeNode 11 72 10 [5,1,0,8,4,0,2,0,7,3] [9] [] t99048 = true := by
  decide +kernel
def t99047 : CertTree := (.advance 8 10 t137927)
theorem t99047_ok : checkTreeNode 11 72 10 [5,1,8,0,4,0,2,0,7,3] [] [] t99047 = true := by
  dsimp only [t99047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137927_ok]
  decide +kernel
def t99046 : CertTree := (.branch false t137923 [(2,t137924),(3,t137925),(5,t137926)])
theorem t99046_ok : checkTreeNode 11 72 10 [5,1,0,0,4,0,2,7,8,3] [] [] t99046 = true := by
  dsimp only [t99046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137923_ok,t137924_ok,t137925_ok,t137926_ok]
  decide +kernel
def t99045 : CertTree := (.branch false t137919 [(2,t137920),(5,t137921),(8,t137922)])
theorem t99045_ok : checkTreeNode 11 72 10 [5,1,0,8,4,0,2,7,0,3] [] [] t99045 = true := by
  dsimp only [t99045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137919_ok,t137920_ok,t137921_ok,t137922_ok]
  decide +kernel
def t99044 : CertTree := (.advance 6 8 t137918)
theorem t99044_ok : checkTreeNode 11 72 10 [5,1,0,7,4,0,2,8,9,3] [] [] t99044 = true := by
  dsimp only [t99044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137918_ok]
  decide +kernel
def t99043 : CertTree := (.conflictDup 3 5 5 7)
theorem t99043_ok : checkTreeNode 11 72 10 [5,1,0,7,4,9,2,8,0,3] [] [] t99043 = true := by
  decide +kernel
def t99042 : CertTree := (.conflictDup 1 3 6 8)
theorem t99042_ok : checkTreeNode 11 72 10 [5,1,9,7,4,0,2,8,0,3] [] [] t99042 = true := by
  decide +kernel
def t99041 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t99041_ok : checkTreeNode 11 72 10 [5,1,0,7,4,0,2,8,0,3] [9] [] t99041 = true := by
  decide +kernel
def t99040 : CertTree := (.branch false t137914 [(3,t137915),(5,t137916),(7,t137917)])
theorem t99040_ok : checkTreeNode 11 72 10 [5,1,7,0,4,0,2,0,9,3] [] [] t99040 = true := by
  dsimp only [t99040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137914_ok,t137915_ok,t137916_ok,t137917_ok]
  decide +kernel
def t99039 : CertTree := (.branch false t137910 [(3,t137911),(5,t137912),(8,t137913)])
theorem t99039_ok : checkTreeNode 11 72 10 [5,1,7,0,4,0,2,9,0,3] [] [] t99039 = true := by
  dsimp only [t99039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137910_ok,t137911_ok,t137912_ok,t137913_ok]
  decide +kernel
def t99038 : CertTree := (.conflictDup 0 3 4 6)
theorem t99038_ok : checkTreeNode 11 72 10 [5,1,7,0,4,9,2,0,0,3] [] [] t99038 = true := by
  decide +kernel
def t99037 : CertTree := (.conflictDup 0 3 3 5)
theorem t99037_ok : checkTreeNode 11 72 10 [5,1,7,9,4,0,2,0,0,3] [] [] t99037 = true := by
  decide +kernel
def t99036 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t99036_ok : checkTreeNode 11 72 10 [5,1,7,0,4,0,2,0,0,3] [9] [] t99036 = true := by
  decide +kernel
def t60973 : CertTree := (.branch false t99058 [(2,t99059),(3,t99060),(5,t99061),(7,t99062)])
theorem t60973_ok : checkTreeNode 11 72 9 [6,1,0,0,4,0,2,0,5,3] [] [] t60973 = true := by
  dsimp only [t60973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99058_ok,t99059_ok,t99060_ok,t99061_ok,t99062_ok]
  decide +kernel
def t60972 : CertTree := (.conflictDup 6 8 8 10)
theorem t60972_ok : checkTreeNode 11 72 9 [0,1,5,0,4,0,2,8,7,3] [] [] t60972 = true := by
  decide +kernel
def t60971 : CertTree := (.conflictDup 5 7 8 10)
theorem t60971_ok : checkTreeNode 11 72 9 [0,1,5,0,4,8,2,0,7,3] [] [] t60971 = true := by
  decide +kernel
def t60970 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t60970_ok : checkTreeNode 11 72 9 [0,1,5,8,4,0,2,0,7,3] [] [] t60970 = true := by
  decide +kernel
def t60969 : CertTree := (.advance 0 2 t99057)
theorem t60969_ok : checkTreeNode 11 72 9 [8,1,5,0,4,0,2,0,7,3] [] [] t60969 = true := by
  dsimp only [t60969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99057_ok]
  decide +kernel
def t60968 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t60968_ok : checkTreeNode 11 72 9 [0,1,5,0,4,0,2,0,7,3] [8] [] t60968 = true := by
  decide +kernel
def t60967 : CertTree := (.branch false t99052 [(3,t99053),(5,t99054),(7,t99055),(8,t99056)])
theorem t60967_ok : checkTreeNode 11 72 9 [7,1,5,0,4,0,2,0,0,3] [] [] t60967 = true := by
  dsimp only [t60967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99052_ok,t99053_ok,t99054_ok,t99055_ok,t99056_ok]
  decide +kernel
def t60966 : CertTree := (.conflictDup 6 8 8 10)
theorem t60966_ok : checkTreeNode 11 72 9 [5,1,0,0,4,0,2,8,7,3] [] [] t60966 = true := by
  decide +kernel
def t60965 : CertTree := (.conflictDup 5 7 8 10)
theorem t60965_ok : checkTreeNode 11 72 9 [5,1,0,0,4,8,2,0,7,3] [] [] t60965 = true := by
  decide +kernel
def t60964 : CertTree := (.branch false t99048 [(2,t99049),(5,t99050),(7,t99051)])
theorem t60964_ok : checkTreeNode 11 72 9 [5,1,0,8,4,0,2,0,7,3] [] [] t60964 = true := by
  dsimp only [t60964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99048_ok,t99049_ok,t99050_ok,t99051_ok]
  decide +kernel
def t60963 : CertTree := (.advance 1 3 t99047)
theorem t60963_ok : checkTreeNode 11 72 9 [5,1,8,0,4,0,2,0,7,3] [] [] t60963 = true := by
  dsimp only [t60963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99047_ok]
  decide +kernel
def t60962 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t60962_ok : checkTreeNode 11 72 9 [5,1,0,0,4,0,2,0,7,3] [8] [] t60962 = true := by
  decide +kernel
def t60961 : CertTree := (.advance 6 8 t99046)
theorem t60961_ok : checkTreeNode 11 72 9 [5,1,0,0,4,0,2,7,8,3] [] [] t60961 = true := by
  dsimp only [t60961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99046_ok]
  decide +kernel
def t60960 : CertTree := (.dual 8 [(1,p 0x15292814938f24418818c2),(1,p 0x14948b1c318818c2)] [])
theorem t60960_ok : checkTreeNode 11 72 9 [5,1,0,0,4,8,2,7,0,3] [] [] t60960 = true := by
  decide +kernel
def t60959 : CertTree := (.advance 6 8 t99045)
theorem t60959_ok : checkTreeNode 11 72 9 [5,1,0,8,4,0,2,7,0,3] [] [] t60959 = true := by
  dsimp only [t60959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99045_ok]
  decide +kernel
def t60958 : CertTree := (.conflictDup 1 3 6 8)
theorem t60958_ok : checkTreeNode 11 72 9 [5,1,8,0,4,0,2,7,0,3] [] [] t60958 = true := by
  decide +kernel
def t60957 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t60957_ok : checkTreeNode 11 72 9 [5,1,0,0,4,0,2,7,0,3] [8] [] t60957 = true := by
  decide +kernel
def t60956 : CertTree := (.conflictDup 3 5 8 10)
theorem t60956_ok : checkTreeNode 11 72 9 [5,1,0,7,4,0,2,0,8,3] [] [] t60956 = true := by
  decide +kernel
def t60955 : CertTree := (.branch false t99041 [(2,t99042),(5,t99043),(8,t99044)])
theorem t60955_ok : checkTreeNode 11 72 9 [5,1,0,7,4,0,2,8,0,3] [] [] t60955 = true := by
  dsimp only [t60955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99041_ok,t99042_ok,t99043_ok,t99044_ok]
  decide +kernel
def t60954 : CertTree := (.dual 9997 [(714,p 0x555290714830a41442083c718830c2),(715,p 0x264210),(2142,p 0x4a52)] [])
theorem t60954_ok : checkTreeNode 11 72 9 [5,1,0,7,4,8,2,0,0,3] [] [] t60954 = true := by
  decide +kernel
def t60953 : CertTree := (.dual 2 [(1,p 0x1544841c398c)] [])
theorem t60953_ok : checkTreeNode 11 72 9 [5,1,8,7,4,0,2,0,0,3] [] [] t60953 = true := by
  decide +kernel
def t60952 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t60952_ok : checkTreeNode 11 72 9 [5,1,0,7,4,0,2,0,0,3] [8] [] t60952 = true := by
  decide +kernel
def t60951 : CertTree := (.branch false t99036 [(3,t99037),(5,t99038),(7,t99039),(8,t99040)])
theorem t60951_ok : checkTreeNode 11 72 9 [5,1,7,0,4,0,2,0,0,3] [] [] t60951 = true := by
  dsimp only [t60951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99036_ok,t99037_ok,t99038_ok,t99039_ok,t99040_ok]
  decide +kernel
def t31126 : CertTree := (.advance 8 10 t60973)
theorem t31126_ok : checkTreeNode 11 72 8 [6,1,0,0,4,0,2,0,5,3] [] [] t31126 = true := by
  dsimp only [t31126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60973_ok]
  decide +kernel
def t31125 : CertTree := (.branch false t60968 [(0,t60969),(3,t60970),(5,t60971),(7,t60972)])
theorem t31125_ok : checkTreeNode 11 72 8 [0,1,5,0,4,0,2,0,7,3] [] [] t31125 = true := by
  dsimp only [t31125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60968_ok,t60969_ok,t60970_ok,t60971_ok,t60972_ok]
  decide +kernel
def t31124 : CertTree := (.dual 10000 [(256,p 0xa94940a49c992628f14830a4109),(1026,p 0xa94940a49c88e628d1483084109),(256,p 0x1529281493911cc50a4207),(257,p 0x129485),(3590,p 0x3)] [])
theorem t31124_ok : checkTreeNode 11 72 8 [0,1,5,0,4,0,2,7,0,3] [] [] t31124 = true := by
  decide +kernel
def t31123 : CertTree := (.dual 10001 [(667,p 0xaaa520e210610828d14830a410b),(666,p 0x2aa92838b14830a4107),(1334,p 0xa908407),(666,p 0x3)] [])
theorem t31123_ok : checkTreeNode 11 72 8 [0,1,5,0,4,7,2,0,0,3] [] [] t31123 = true := by
  decide +kernel
def t31122 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t31122_ok : checkTreeNode 11 72 8 [0,1,5,7,4,0,2,0,0,3] [] [] t31122 = true := by
  decide +kernel
def t31121 : CertTree := (.advance 0 2 t60967)
theorem t31121_ok : checkTreeNode 11 72 8 [7,1,5,0,4,0,2,0,0,3] [] [] t31121 = true := by
  dsimp only [t31121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60967_ok]
  decide +kernel
def t31120 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t31120_ok : checkTreeNode 11 72 8 [0,1,5,0,4,0,2,0,0,3] [7] [] t31120 = true := by
  decide +kernel
def t31119 : CertTree := (.branch false t60962 [(2,t60963),(3,t60964),(5,t60965),(7,t60966)])
theorem t31119_ok : checkTreeNode 11 72 8 [5,1,0,0,4,0,2,0,7,3] [] [] t31119 = true := by
  dsimp only [t31119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60962_ok,t60963_ok,t60964_ok,t60965_ok,t60966_ok]
  decide +kernel
def t31118 : CertTree := (.branch false t60957 [(2,t60958),(3,t60959),(5,t60960),(8,t60961)])
theorem t31118_ok : checkTreeNode 11 72 8 [5,1,0,0,4,0,2,7,0,3] [] [] t31118 = true := by
  dsimp only [t31118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60957_ok,t60958_ok,t60959_ok,t60960_ok,t60961_ok]
  decide +kernel
def t31117 : CertTree := (.dual 2 [(1,p 0x1544841c58e18c4)] [])
theorem t31117_ok : checkTreeNode 11 72 8 [5,1,0,0,4,7,2,0,0,3] [] [] t31117 = true := by
  decide +kernel
def t31116 : CertTree := (.branch false t60952 [(2,t60953),(5,t60954),(7,t60955),(8,t60956)])
theorem t31116_ok : checkTreeNode 11 72 8 [5,1,0,7,4,0,2,0,0,3] [] [] t31116 = true := by
  dsimp only [t31116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60952_ok,t60953_ok,t60954_ok,t60955_ok,t60956_ok]
  decide +kernel
def t31115 : CertTree := (.advance 1 3 t60951)
theorem t31115_ok : checkTreeNode 11 72 8 [5,1,7,0,4,0,2,0,0,3] [] [] t31115 = true := by
  dsimp only [t31115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60951_ok]
  decide +kernel
def t31114 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t31114_ok : checkTreeNode 11 72 8 [5,1,0,0,4,0,2,0,0,3] [7] [] t31114 = true := by
  decide +kernel
def t13024 : CertTree := (.conflictDup 6 8 8 10)
theorem t13024_ok : checkTreeNode 11 72 7 [0,1,0,0,4,0,2,6,5,3] [] [] t13024 = true := by
  decide +kernel
def t13023 : CertTree := (.conflictDup 5 7 8 10)
theorem t13023_ok : checkTreeNode 11 72 7 [0,1,0,0,4,6,2,0,5,3] [] [] t13023 = true := by
  decide +kernel
def t13022 : CertTree := (.dual 16 [(1,p 0x54a41c990628731058a3109),(1,p 0x54a41c88e628731058a3109),(4,p 0x5)] [])
theorem t13022_ok : checkTreeNode 11 72 7 [0,1,0,6,4,0,2,0,5,3] [] [] t13022 = true := by
  decide +kernel
def t13021 : CertTree := (.dual 10001 [(86,p 0x54a41ca94628f1c830e410b),(173,p 0x54a41c88e628b14830a4107),(1293,p 0x54a41c78e628b14830a4107),(2586,p 0xc6305)] [])
theorem t13021_ok : checkTreeNode 11 72 7 [0,1,6,0,4,0,2,0,5,3] [] [] t13021 = true := by
  decide +kernel
def t13020 : CertTree := (.advance 0 2 t31126)
theorem t13020_ok : checkTreeNode 11 72 7 [6,1,0,0,4,0,2,0,5,3] [] [] t13020 = true := by
  dsimp only [t13020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31126_ok]
  decide +kernel
def t13019 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t13019_ok : checkTreeNode 11 72 7 [0,1,0,0,4,0,2,0,5,3] [6] [] t13019 = true := by
  decide +kernel
def t13018 : CertTree := (.branch false t31120 [(0,t31121),(3,t31122),(5,t31123),(7,t31124),(8,t31125)])
theorem t13018_ok : checkTreeNode 11 72 7 [0,1,5,0,4,0,2,0,0,3] [] [] t13018 = true := by
  dsimp only [t13018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31120_ok,t31121_ok,t31122_ok,t31123_ok,t31124_ok,t31125_ok]
  decide +kernel
def t13017 : CertTree := (.branch false t31114 [(2,t31115),(3,t31116),(5,t31117),(7,t31118),(8,t31119)])
theorem t13017_ok : checkTreeNode 11 72 7 [5,1,0,0,4,0,2,0,0,3] [] [] t13017 = true := by
  dsimp only [t13017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31114_ok,t31115_ok,t31116_ok,t31117_ok,t31118_ok,t31119_ok]
  decide +kernel
def t4182 : CertTree := (.dual 10003 [(526,p 0xa94838a41889e4883109),(527,p 0xa94838a41879e4883107),(2105,p 0x5923863105),(1053,p 0x5884205)] [])
theorem t4182_ok : checkTreeNode 11 72 6 [0,1,0,0,0,4,2,0,5,3] [] [] t4182 = true := by
  decide +kernel
def t4181 : CertTree := (.dual 30 [(1,p 0x15292814938a49889e68a310b),(2,p 0xa94940a49c79a5883109),(2,p 0x54a4a06963863107),(1,p 0xa4a45884205),(9,p 0x3)] [])
theorem t4181_ok : checkTreeNode 11 72 6 [0,1,0,0,0,4,2,5,0,3] [] [] t4181 = true := by
  decide +kernel
def t4180 : CertTree := (.dual 9998 [(431,p 0x1554a41c520c29052278e310d),(86,p 0x1554a41c520c29051e58a3107),(1681,p 0x5512107123863105),(733,p 0x2929084205)] [])
theorem t4180_ok : checkTreeNode 11 72 6 [0,1,0,0,5,4,2,0,0,3] [] [] t4180 = true := by
  decide +kernel
def t4179 : CertTree := (.dual 8 [(1,p 0x1554a41c4a0c3c729058a3109),(1,p 0x129485)] [])
theorem t4179_ok : checkTreeNode 11 72 6 [0,1,0,5,0,4,2,0,0,3] [] [] t4179 = true := by
  decide +kernel
def t4178 : CertTree := (.conflictDup 1 3 5 7)
theorem t4178_ok : checkTreeNode 11 72 6 [0,1,5,0,0,4,2,0,0,3] [] [] t4178 = true := by
  decide +kernel
def t4177 : CertTree := (.conflictDup 0 2 5 7)
theorem t4177_ok : checkTreeNode 11 72 6 [5,1,0,0,0,4,2,0,0,3] [] [] t4177 = true := by
  decide +kernel
def t4176 : CertTree := (.dual 30 [(1,p 0x2aa94838a41889e68a310b),(2,p 0x2aa94838841879a5883109),(2,p 0x54a4206963863107),(1,p 0xa4a45884205),(9,p 0x3)] [])
theorem t4176_ok : checkTreeNode 11 72 6 [0,1,0,0,0,4,2,0,0,3] [5] [] t4176 = true := by
  decide +kernel
def t4175 : CertTree := (.branch false t13019 [(0,t13020),(2,t13021),(3,t13022),(5,t13023),(7,t13024)])
theorem t4175_ok : checkTreeNode 11 72 6 [0,1,0,0,4,0,2,0,5,3] [] [] t4175 = true := by
  dsimp only [t4175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13019_ok,t13020_ok,t13021_ok,t13022_ok,t13023_ok,t13024_ok]
  decide +kernel
def t4174 : CertTree := (.dual 10000 [(667,p 0x15292814939320c51e58a3109),(666,p 0x15292814939120c51658a3107),(1334,p 0x129485),(1333,p 0x5)] [])
theorem t4174_ok : checkTreeNode 11 72 6 [0,1,0,0,4,0,2,5,0,3] [] [] t4174 = true := by
  decide +kernel
def t4173 : CertTree := (.dual 9998 [(431,p 0x1554a41c520c29052278e310d),(86,p 0x1554a41c520c29051e58a3107),(1681,p 0x5512107123863105),(733,p 0x2929084205)] [])
theorem t4173_ok : checkTreeNode 11 72 6 [0,1,0,0,4,5,2,0,0,3] [] [] t4173 = true := by
  decide +kernel
def t4172 : CertTree := (.dual 8 [(1,p 0x1554a41c890628731058a3109),(1,p 0x149485)] [])
theorem t4172_ok : checkTreeNode 11 72 6 [0,1,0,5,4,0,2,0,0,3] [] [] t4172 = true := by
  decide +kernel
def t4171 : CertTree := (.advance 1 3 t13018)
theorem t4171_ok : checkTreeNode 11 72 6 [0,1,5,0,4,0,2,0,0,3] [] [] t4171 = true := by
  dsimp only [t4171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13018_ok]
  decide +kernel
def t4170 : CertTree := (.advance 0 2 t13017)
theorem t4170_ok : checkTreeNode 11 72 6 [5,1,0,0,4,0,2,0,0,3] [] [] t4170 = true := by
  dsimp only [t4170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13017_ok]
  decide +kernel
def t4169 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e68a310b),(2,p 0x2aa9483911cc51a5883109),(2,p 0xa94840f18c5163863107),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t4169_ok : checkTreeNode 11 72 6 [0,1,0,0,4,0,2,0,0,3] [5] [] t4169 = true := by
  decide +kernel
def t1010 : CertTree := (.dual 25 [(1,p 0x2a525029272689e58a3109),(1,p 0x2a52502927228964883109),(1,p 0x2a52502927227964883109),(1,p 0x2a52502927227964883107),(2,p 0x5884205),(1,p 0xa5285),(2,p 0x5)] [])
theorem t1010_ok : checkTreeNode 11 72 5 [0,1,0,0,0,0,2,4,0,3] [] [] t1010 = true := by
  decide +kernel
def t1009 : CertTree := (.branch false t4176 [(0,t4177),(2,t4178),(3,t4179),(4,t4180),(7,t4181),(8,t4182)])
theorem t1009_ok : checkTreeNode 11 72 5 [0,1,0,0,0,4,2,0,0,3] [] [] t1009 = true := by
  dsimp only [t1009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4176_ok,t4177_ok,t4178_ok,t4179_ok,t4180_ok,t4181_ok,t4182_ok]
  decide +kernel
def t1008 : CertTree := (.branch false t4169 [(0,t4170),(2,t4171),(3,t4172),(5,t4173),(7,t4174),(8,t4175)])
theorem t1008_ok : checkTreeNode 11 72 5 [0,1,0,0,4,0,2,0,0,3] [] [] t1008 = true := by
  dsimp only [t1008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4169_ok,t4170_ok,t4171_ok,t4172_ok,t4173_ok,t4174_ok,t4175_ok]
  decide +kernel
end Pure11L72
