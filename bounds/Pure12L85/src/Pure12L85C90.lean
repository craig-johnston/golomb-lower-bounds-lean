import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t137484 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t137484_ok : checkTreeNode 12 85 12 [1,0,4,3,0,9,5,10,11,6,2] [] [] t137484 = true := by
  decide +kernel
def t137483 : CertTree := (.conflictDup 3 5 5 7)
theorem t137483_ok : checkTreeNode 12 85 12 [1,0,4,3,11,9,5,10,0,6,2] [] [] t137483 = true := by
  decide +kernel
def t137482 : CertTree := (.conflictDup 1 3 6 8)
theorem t137482_ok : checkTreeNode 12 85 12 [1,11,4,3,0,9,5,10,0,6,2] [] [] t137482 = true := by
  decide +kernel
def t137481 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t137481_ok : checkTreeNode 12 85 12 [1,0,4,3,0,9,5,10,0,6,2] [11] [] t137481 = true := by
  decide +kernel
def t98958 : CertTree := (.dual 10002 [(714,p 0x2e5a0e25061e39481ca3162882),(179,p 0x2e4a0e21061e314814a3122082),(536,p 0x990838b14a4122082)] [])
theorem t98958_ok : checkTreeNode 12 85 11 [1,0,4,3,0,9,5,0,10,6,2] [] [] t98958 = true := by
  decide +kernel
def t98957 : CertTree := (.branch false t137481 [(1,t137482),(4,t137483),(8,t137484)])
theorem t98957_ok : checkTreeNode 12 85 11 [1,0,4,3,0,9,5,10,0,6,2] [] [] t98957 = true := by
  dsimp only [t98957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137481_ok,t137482_ok,t137483_ok,t137484_ok]
  decide +kernel
def t98956 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t98956_ok : checkTreeNode 12 85 11 [1,0,4,3,10,9,5,0,0,6,2] [] [] t98956 = true := by
  decide +kernel
def t98955 : CertTree := (.conflictDup 1 3 5 7)
theorem t98955_ok : checkTreeNode 12 85 11 [1,10,4,3,0,9,5,0,0,6,2] [] [] t98955 = true := by
  decide +kernel
def t98954 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t98954_ok : checkTreeNode 12 85 11 [1,0,4,3,0,9,5,0,0,6,2] [10] [] t98954 = true := by
  decide +kernel
def t62170 : CertTree := (.conflictDup 6 8 8 11)
theorem t62170_ok : checkTreeNode 12 85 10 [1,0,0,4,3,0,6,9,5,8,2] [] [] t62170 = true := by
  decide +kernel
def t62169 : CertTree := (.conflictDup 5 7 8 11)
theorem t62169_ok : checkTreeNode 12 85 10 [1,0,0,4,3,9,6,0,5,8,2] [] [] t62169 = true := by
  decide +kernel
def t62168 : CertTree := (.conflictDup 2 4 8 10)
theorem t62168_ok : checkTreeNode 12 85 10 [1,0,9,4,3,0,6,0,5,8,2] [] [] t62168 = true := by
  decide +kernel
def t62167 : CertTree := (.conflictDup 0 2 9 11)
theorem t62167_ok : checkTreeNode 12 85 10 [1,9,0,4,3,0,6,0,5,8,2] [] [] t62167 = true := by
  decide +kernel
def t62166 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t62166_ok : checkTreeNode 12 85 10 [1,0,0,4,3,0,6,0,5,8,2] [9] [] t62166 = true := by
  decide +kernel
def t61006 : CertTree := (.conflictDup 6 8 8 11)
theorem t61006_ok : checkTreeNode 12 85 10 [1,0,0,3,4,0,6,9,5,8,2] [] [] t61006 = true := by
  decide +kernel
def t61005 : CertTree := (.conflictDup 5 7 8 11)
theorem t61005_ok : checkTreeNode 12 85 10 [1,0,0,3,4,9,6,0,5,8,2] [] [] t61005 = true := by
  decide +kernel
def t61004 : CertTree := (.dual 20 [(1,p 0x2e5a0e44731439881cc3162882),(1,p 0x2e5a0e447314398818c3162882),(1,p 0x890838f18c50e1882)] [])
theorem t61004_ok : checkTreeNode 12 85 10 [1,0,9,3,4,0,6,0,5,8,2] [] [] t61004 = true := by
  decide +kernel
def t61003 : CertTree := (.conflictDup 0 2 9 11)
theorem t61003_ok : checkTreeNode 12 85 10 [1,9,0,3,4,0,6,0,5,8,2] [] [] t61003 = true := by
  decide +kernel
def t61002 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t61002_ok : checkTreeNode 12 85 10 [1,0,0,3,4,0,6,0,5,8,2] [9] [] t61002 = true := by
  decide +kernel
def t61001 : CertTree := (.dual 10005 [(313,p 0x5cb41c99e39481ca3162882),(781,p 0x5c941c89e314814a3122082),(469,p 0x4c841c79a294814a3122082)] [])
theorem t61001_ok : checkTreeNode 12 85 10 [1,0,4,3,0,0,5,0,9,6,2] [] [] t61001 = true := by
  decide +kernel
def t61000 : CertTree := (.dual 10004 [(313,p 0xb96940b49c9a239481ca3162882),(624,p 0xb96940949c89e314814a3122082),(626,p 0x5c94a089a294814a3122082)] [])
theorem t61000_ok : checkTreeNode 12 85 10 [1,0,4,3,0,0,5,9,0,6,2] [] [] t61000 = true := by
  decide +kernel
def t60999 : CertTree := (.branch false t98954 [(1,t98955),(4,t98956),(7,t98957),(8,t98958)])
theorem t60999_ok : checkTreeNode 12 85 10 [1,0,4,3,0,9,5,0,0,6,2] [] [] t60999 = true := by
  dsimp only [t60999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98954_ok,t98955_ok,t98956_ok,t98957_ok,t98958_ok]
  decide +kernel
def t60998 : CertTree := (.dual 10000 [(1000,p 0xbae5a0e447314398818c3162882),(333,p 0x2e890838f18c50e1882),(334,p 0x421018c60a1082)] [])
theorem t60998_ok : checkTreeNode 12 85 10 [1,0,4,3,9,0,5,0,0,6,2] [] [] t60998 = true := by
  decide +kernel
def t60997 : CertTree := (.dual 10000 [(3333,p 0x1744841c7962948),(3334,p 0x21081a294a)] [])
theorem t60997_ok : checkTreeNode 12 85 10 [1,9,4,3,0,0,5,0,0,6,2] [] [] t60997 = true := by
  decide +kernel
def t60996 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t60996_ok : checkTreeNode 12 85 10 [1,0,4,3,0,0,5,0,0,6,2] [9] [] t60996 = true := by
  decide +kernel
def t33065 : CertTree := (.branch false t62166 [(1,t62167),(2,t62168),(5,t62169),(7,t62170)])
theorem t33065_ok : checkTreeNode 12 85 9 [1,0,0,4,3,0,6,0,5,8,2] [] [] t33065 = true := by
  dsimp only [t33065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62166_ok,t62167_ok,t62168_ok,t62169_ok,t62170_ok]
  decide +kernel
def t33064 : CertTree := (.dual 10002 [(531,p 0x172d4916a40b51c99062873106962882),(439,p 0xb96a48b52088e62873106962882),(151,p 0xb96a48a52068c628631048a1082),(19,p 0x172d491a318a18c40a1082),(34,p 0x1729491a318a18c40a1082),(351,p 0x2e529218c60a1082),(215,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t33064_ok : checkTreeNode 12 85 9 [1,0,0,4,3,0,6,8,5,0,2] [] [] t33064 = true := by
  decide +kernel
def t33063 : CertTree := (.dual 9998 [(294,p 0x172d492e5a0e290614828841079a3082),(294,p 0xb96a497290712830941469a3082),(294,p 0x2e5a924c841c38e1882),(294,p 0xb96a48942038e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t33063_ok : checkTreeNode 12 85 9 [1,0,0,4,3,8,6,0,5,0,2] [] [] t33063 = true := by
  decide +kernel
def t33062 : CertTree := (.dual 10002 [(531,p 0x172d492e5a0e4c8314398818c3162882),(439,p 0x172d492e4a0e447314398818c3162882),(151,p 0x2e5a9229081a318a18c40a1082),(19,p 0x2e5a9225081a318a18c40a1082),(15,p 0x2e529225081a318a18c40a1082),(19,p 0x2e529221081a318a18c40a1082),(351,p 0x5ca524421018c60a1082),(195,p 0xb528421018c60a1082),(20,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t33062_ok : checkTreeNode 12 85 9 [1,0,8,4,3,0,6,0,5,0,2] [] [] t33062 = true := by
  decide +kernel
def t33061 : CertTree := (.dual 10003 [(769,p 0x172d492e5a0e4c8314398834518828c2),(257,p 0x172d492e4a0e3c731439882c518828c2),(769,p 0xb528318c),(769,p 0x5294)] [])
theorem t33061_ok : checkTreeNode 12 85 9 [1,8,0,4,3,0,6,0,5,0,2] [] [] t33061 = true := by
  decide +kernel
def t33060 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t33060_ok : checkTreeNode 12 85 9 [1,0,0,4,3,0,6,0,5,0,2] [8] [] t33060 = true := by
  decide +kernel
def t32361 : CertTree := (.branch false t61002 [(1,t61003),(2,t61004),(5,t61005),(7,t61006)])
theorem t32361_ok : checkTreeNode 12 85 9 [1,0,0,3,4,0,6,0,5,8,2] [] [] t32361 = true := by
  dsimp only [t32361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61002_ok,t61003_ok,t61004_ok,t61005_ok,t61006_ok]
  decide +kernel
def t32360 : CertTree := (.dual 10002 [(531,p 0x172d4916a40b51c99062873106962882),(439,p 0xb96a48b52088e62873106962882),(151,p 0xb96a48a52068c628631048a1082),(19,p 0x172d491a318a18c40a1082),(34,p 0x1729491a318a18c40a1082),(351,p 0x2e529218c60a1082),(215,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t32360_ok : checkTreeNode 12 85 9 [1,0,0,3,4,0,6,8,5,0,2] [] [] t32360 = true := by
  decide +kernel
def t32359 : CertTree := (.dual 10002 [(531,p 0xb96a4972d071283084146962882),(439,p 0x5cb524b9283884186962882),(151,p 0xb96a48a42048a1082),(19,p 0x2e5a9225080a1082),(15,p 0x2e529225080a1082),(370,p 0x2e529221080a1082),(195,p 0x5a9421080a1082),(371,p 0x2d4a0a1082)] [])
theorem t32359_ok : checkTreeNode 12 85 9 [1,0,0,3,4,8,6,0,5,0,2] [] [] t32359 = true := by
  decide +kernel
def t32358 : CertTree := (.dual 10002 [(531,p 0x172d492e5a0e4c8314398818c3162882),(439,p 0x172d492e4a0e447314398818c3162882),(151,p 0x2e5a9229081a318a18c40a1082),(19,p 0x2e5a9225081a318a18c40a1082),(15,p 0x2e529225081a318a18c40a1082),(19,p 0x2e529221081a318a18c40a1082),(351,p 0x5ca524421018c60a1082),(195,p 0xb528421018c60a1082),(20,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t32358_ok : checkTreeNode 12 85 9 [1,0,8,3,4,0,6,0,5,0,2] [] [] t32358 = true := by
  decide +kernel
def t32357 : CertTree := (.dual 10003 [(769,p 0x172d492e5a0e4c8314398834518828c2),(257,p 0x172d492e4a0e3c731439882c518828c2),(769,p 0xb528318c),(769,p 0x5294)] [])
theorem t32357_ok : checkTreeNode 12 85 9 [1,8,0,3,4,0,6,0,5,0,2] [] [] t32357 = true := by
  decide +kernel
def t32356 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t32356_ok : checkTreeNode 12 85 9 [1,0,0,3,4,0,6,0,5,0,2] [8] [] t32356 = true := by
  decide +kernel
def t32355 : CertTree := (.branch false t60996 [(1,t60997),(4,t60998),(5,t60999),(7,t61000),(8,t61001)])
theorem t32355_ok : checkTreeNode 12 85 9 [1,0,4,3,0,0,5,0,0,6,2] [] [] t32355 = true := by
  dsimp only [t32355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60996_ok,t60997_ok,t60998_ok,t60999_ok,t61000_ok,t61001_ok]
  decide +kernel
def t16579 : CertTree := (.branch false t33060 [(1,t33061),(2,t33062),(5,t33063),(7,t33064),(9,t33065)])
theorem t16579_ok : checkTreeNode 12 85 8 [1,0,0,4,3,0,6,0,5,0,2] [] [] t16579 = true := by
  dsimp only [t16579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33060_ok,t33061_ok,t33062_ok,t33063_ok,t33064_ok,t33065_ok]
  decide +kernel
def t16188 : CertTree := (.branch false t32356 [(1,t32357),(2,t32358),(5,t32359),(7,t32360),(9,t32361)])
theorem t16188_ok : checkTreeNode 12 85 8 [1,0,0,3,4,0,6,0,5,0,2] [] [] t16188 = true := by
  dsimp only [t16188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32356_ok,t32357_ok,t32358_ok,t32359_ok,t32360_ok,t32361_ok]
  decide +kernel
def t16187 : CertTree := (.advance 9 11 t32355)
theorem t16187_ok : checkTreeNode 12 85 8 [1,0,4,3,0,0,5,0,0,6,2] [] [] t16187 = true := by
  dsimp only [t16187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32355_ok]
  decide +kernel
def t8659 : CertTree := (.dual 10000 [(385,p 0x2d072279a5922082),(384,p 0x2d072279a58e1882),(3077,p 0x1a59238a1082),(2308,p 0x1a59218c6)] [])
theorem t8659_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,0,6,4,3,2] [] [] t8659 = true := by
  decide +kernel
def t8658 : CertTree := (.dual 10000 [(385,p 0x172d072279a5922082),(384,p 0x172d072279a58e1882),(3077,p 0x21081a59238a1082),(2308,p 0x1a59218c6)] [])
theorem t8658_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,6,0,4,3,2] [] [] t8658 = true := by
  decide +kernel
def t8657 : CertTree := (.dual 10005 [(152,p 0x175cb39889e6922082),(757,p 0x1744739869648e1882),(606,p 0x153c739869648a1082),(2424,p 0x44739c59238a1082),(2122,p 0x739c59218c6)] [])
theorem t8657_ok : checkTreeNode 12 85 7 [1,0,0,0,0,6,0,0,4,3,2] [] [] t8657 = true := by
  decide +kernel
def t8656 : CertTree := (.dual 10002 [(1667,p 0x174cf1cc51a58e1882),(1666,p 0xf18c61238a1082)] [])
theorem t8656_ok : checkTreeNode 12 85 7 [1,0,0,0,6,0,0,0,4,3,2] [] [] t8656 = true := by
  decide +kernel
def t8655 : CertTree := (.dual 20 [(1,p 0x175d13c62905922082),(2,p 0x153cf34529048a1082),(1,p 0x44f34529448a1082),(4,p 0x44f34529438a1082),(3,p 0xf34529418c6)] [])
theorem t8655_ok : checkTreeNode 12 85 7 [1,0,0,6,0,0,0,0,4,3,2] [] [] t8655 = true := by
  decide +kernel
def t8654 : CertTree := (.dual 10003 [(455,p 0x175d13cd1483122082),(909,p 0x173cf34b10830e1882),(1818,p 0x44f34b10840a1082),(454,p 0x89e6962108),(1819,p 0x1e6962108),(454,p 0x79a294a)] [])
theorem t8654_ok : checkTreeNode 12 85 7 [1,0,6,0,0,0,0,0,4,3,2] [] [] t8654 = true := by
  decide +kernel
def t8653 : CertTree := (.conflictDup 0 2 8 10)
theorem t8653_ok : checkTreeNode 12 85 7 [1,6,0,0,0,0,0,0,4,3,2] [] [] t8653 = true := by
  decide +kernel
def t8652 : CertTree := (.dual 48 [(2,p 0x2eba689e6962882),(1,p 0x2e9a279a5922082),(2,p 0x2e8a279a4922082),(3,p 0x2289e69638e1882),(1,p 0x44f34b10840a1082)] [])
theorem t8652_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,0,0,4,3,2] [6] [] t8652 = true := by
  decide +kernel
def t8410 : CertTree := (.dual 50 [(2,p 0x5d320c51e6962882),(2,p 0x4d11cc51a5922082),(1,p 0x44f18c51a38e1882),(4,p 0x44f18c51638e1882),(1,p 0x3cd18c51638a1082)] [])
theorem t8410_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,0,3,4,6,2] [] [] t8410 = true := by
  decide +kernel
def t8409 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39320c51e6962882),(1,p 0x172d4916a4111cc51a5922082),(2,p 0x172d4916a4111cc51a4922082),(3,p 0xb96a48f18c51638e1882),(1,p 0xb528318c10840a1082)] [])
theorem t8409_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,6,3,4,0,2] [] [] t8409 = true := by
  decide +kernel
def t8408 : CertTree := (.dual 10000 [(833,p 0x2e5a922d482649cc20e51a6922082),(556,p 0x2e5a922d482641cc1ce51a58e1882),(555,p 0x1729491238a1082),(834,p 0xa1082)] [])
theorem t8408_ok : checkTreeNode 12 85 7 [1,0,0,0,5,6,0,3,4,0,2] [] [] t8408 = true := by
  decide +kernel
def t8407 : CertTree := (.dual 10002 [(588,p 0x2e5a922d482e99062873106962882),(490,p 0x2e5a922d482688e62863105922082),(98,p 0x2e5a922d482668c628631048e1882),(295,p 0x2e5a922d481e68c628631038a1082),(686,p 0xa1082)] [])
theorem t8407_ok : checkTreeNode 12 85 7 [1,0,0,6,5,0,0,3,4,0,2] [] [] t8407 = true := by
  decide +kernel
def t8406 : CertTree := (.dual 10002 [(728,p 0x2e5a922d482e992628d1883162882),(133,p 0x2e5a922d4826990628d1883162882),(464,p 0x2e5a922d482268c628b10830e1882),(298,p 0x16a50d18c50e1882)] [])
theorem t8406_ok : checkTreeNode 12 85 7 [1,0,6,0,5,0,0,3,4,0,2] [] [] t8406 = true := by
  decide +kernel
def t8405 : CertTree := (.conflictDup 0 2 7 9)
theorem t8405_ok : checkTreeNode 12 85 7 [1,6,0,0,5,0,0,3,4,0,2] [] [] t8405 = true := by
  decide +kernel
def t8404 : CertTree := (.dual 48 [(2,p 0x5cb5245a905d320c51e6962882),(1,p 0x5cb5245a904d11cc51a5922082),(2,p 0x5cb5245a904511cc51a4922082),(3,p 0x2e5a9244f18c51638e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t8404_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,0,3,4,0,2] [6] [] t8404 = true := by
  decide +kernel
def t7668 : CertTree := (.dual 10001 [(909,p 0xbae88e62873106962882),(455,p 0x99e78c628631048a1082),(909,p 0x44f18c60a1082)] [])
theorem t7668_ok : checkTreeNode 12 85 7 [1,0,0,4,3,0,0,0,5,6,2] [] [] t7668 = true := by
  decide +kernel
def t7667 : CertTree := (.dual 50 [(4,p 0x2e5a922d482e99062873106962882),(1,p 0x2e5a922d482678c62863105962882),(1,p 0xb96a48f34631438a1082),(1,p 0x16a50f18c60a1082),(3,p 0x5a9418c60a1082)] [])
theorem t7667_ok : checkTreeNode 12 85 7 [1,0,0,4,3,0,0,6,5,0,2] [] [] t7667 = true := by
  decide +kernel
def t7666 : CertTree := (.advance 3 5 t16579)
theorem t7666_ok : checkTreeNode 12 85 7 [1,0,0,4,3,0,6,0,5,0,2] [] [] t7666 = true := by
  dsimp only [t7666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16579_ok]
  decide +kernel
def t7665 : CertTree := (.dual 9998 [(485,p 0x2e5a925d724e612728839069a3082),(243,p 0x2e5a925d324e60e72873906962882),(583,p 0xb96a4933c739848a1082),(582,p 0x2e5a9244739c38a1082)] [])
theorem t7665_ok : checkTreeNode 12 85 7 [1,0,0,4,3,6,0,0,5,0,2] [] [] t7665 = true := by
  decide +kernel
def t7664 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398818c3162882),(1,p 0x172d492e9a2398a18c4122082),(2,p 0x172d492e8a2398a18c4122082),(3,p 0xb96a49144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t7664_ok : checkTreeNode 12 85 7 [1,0,6,4,3,0,0,0,5,0,2] [] [] t7664 = true := by
  decide +kernel
def t7663 : CertTree := (.conflictDup 0 2 3 5)
theorem t7663_ok : checkTreeNode 12 85 7 [1,6,0,4,3,0,0,0,5,0,2] [] [] t7663 = true := by
  decide +kernel
def t7662 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873106962882),(1,p 0x5cb524ba688e62863105922082),(2,p 0x5cb524ba288e62863104922082),(3,p 0x2e5a924513c631438e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t7662_ok : checkTreeNode 12 85 7 [1,0,0,4,3,0,0,0,5,0,2] [6] [] t7662 = true := by
  decide +kernel
def t7460 : CertTree := (.dual 10001 [(909,p 0xbae88e62873106962882),(455,p 0x99e78c628631048a1082),(909,p 0x44f18c60a1082)] [])
theorem t7460_ok : checkTreeNode 12 85 7 [1,0,0,3,4,0,0,0,5,6,2] [] [] t7460 = true := by
  decide +kernel
def t7459 : CertTree := (.dual 50 [(4,p 0x2e5a922d482e99062873106962882),(1,p 0x2e5a922d482678c62863105962882),(1,p 0xb96a48f34631438a1082),(1,p 0x16a50f18c60a1082),(3,p 0x5a9418c60a1082)] [])
theorem t7459_ok : checkTreeNode 12 85 7 [1,0,0,3,4,0,0,6,5,0,2] [] [] t7459 = true := by
  decide +kernel
def t7458 : CertTree := (.advance 3 5 t16188)
theorem t7458_ok : checkTreeNode 12 85 7 [1,0,0,3,4,0,6,0,5,0,2] [] [] t7458 = true := by
  dsimp only [t7458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16188_ok]
  decide +kernel
def t7457 : CertTree := (.dual 10002 [(531,p 0x2e5a925d724e61072873906962882),(439,p 0x2e5a925d320e60e72873906962882),(151,p 0x2e5a9254739c48a1082),(19,p 0xb96a4931ce70a1082),(15,p 0xb94a4931ce70a1082),(370,p 0xb94a4911ce70a1082),(195,p 0x16a5111ce70a1082),(337,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t7457_ok : checkTreeNode 12 85 7 [1,0,0,3,4,6,0,0,5,0,2] [] [] t7457 = true := by
  decide +kernel
def t7456 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398818c3162882),(1,p 0x172d492e9a2398a18c4122082),(2,p 0x172d492e8a2398a18c4122082),(3,p 0xb96a49144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t7456_ok : checkTreeNode 12 85 7 [1,0,6,3,4,0,0,0,5,0,2] [] [] t7456 = true := by
  decide +kernel
def t7455 : CertTree := (.conflictDup 0 2 3 5)
theorem t7455_ok : checkTreeNode 12 85 7 [1,6,0,3,4,0,0,0,5,0,2] [] [] t7455 = true := by
  decide +kernel
def t7454 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873106962882),(1,p 0x5cb524ba688e62863105922082),(2,p 0x5cb524ba288e62863104922082),(3,p 0x2e5a924513c631438e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t7454_ok : checkTreeNode 12 85 7 [1,0,0,3,4,0,0,0,5,0,2] [6] [] t7454 = true := by
  decide +kernel
def t7453 : CertTree := (.advance 2 4 t16187)
theorem t7453_ok : checkTreeNode 12 85 7 [1,0,4,3,0,0,5,0,0,6,2] [] [] t7453 = true := by
  dsimp only [t7453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16187_ok]
  decide +kernel
def t7452 : CertTree := (.dual 10000 [(655,p 0x2e5a925cb41c99e39481ca3162882),(178,p 0x2e5a925cb41c99e394818a3122082),(298,p 0x172d49264a0e3cd14a4122082),(476,p 0x172d4910840f14a50e1882)] [])
theorem t7452_ok : checkTreeNode 12 85 7 [1,0,4,3,0,0,5,0,6,0,2] [] [] t7452 = true := by
  decide +kernel
def t7451 : CertTree := (.dual 10002 [(114,p 0x2eb96940b49cba2414820a31a3082),(454,p 0x2eb96940b49c9a2394818a3162882),(796,p 0x2eb92940949c89a294814a3122082),(113,p 0x2e4a5220c60e1882)] [])
theorem t7451_ok : checkTreeNode 12 85 7 [1,0,4,3,0,0,5,6,0,0,2] [] [] t7451 = true := by
  decide +kernel
def t7450 : CertTree := (.dual 10003 [(556,p 0x2ebae4a0e25061e394818a3122082),(1111,p 0x2eba64a0e21061a314814a3122082),(2222,p 0x5294)] [])
theorem t7450_ok : checkTreeNode 12 85 7 [1,0,4,3,0,6,5,0,0,0,2] [] [] t7450 = true := by
  decide +kernel
def t7449 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398818c3162882),(1,p 0x175d7250722398a18c4122082),(2,p 0x175d7210722398a18c4122082),(3,p 0xbae890838f18c50e1882),(1,p 0xb528421018c60a1082)] [])
theorem t7449_ok : checkTreeNode 12 85 7 [1,0,4,3,6,0,5,0,0,0,2] [] [] t7449 = true := by
  decide +kernel
def t7448 : CertTree := (.conflictDup 0 2 2 4)
theorem t7448_ok : checkTreeNode 12 85 7 [1,6,4,3,0,0,5,0,0,0,2] [] [] t7448 = true := by
  decide +kernel
def t7447 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394818a3162882),(1,p 0x5d75c941c89e314814a3122082),(2,p 0x2ebae420e44f18a4122082),(3,p 0x2eba2420e3cd14a40e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t7447_ok : checkTreeNode 12 85 7 [1,0,4,3,0,0,5,0,0,0,2] [6] [] t7447 = true := by
  decide +kernel
def t3244 : CertTree := (.branch false t8652 [(1,t8653),(2,t8654),(3,t8655),(4,t8656),(5,t8657),(6,t8658),(7,t8659)])
theorem t3244_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,0,0,4,3,2] [] [] t3244 = true := by
  dsimp only [t3244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8652_ok,t8653_ok,t8654_ok,t8655_ok,t8656_ok,t8657_ok,t8658_ok,t8659_ok]
  decide +kernel
def t3237 : CertTree := (.dual 48 [(2,p 0xba689e6962882),(1,p 0x9a279a5922082),(2,p 0x8a279a4922082),(3,p 0x89e69638e1882),(1,p 0xf34b10840a1082)] [])
theorem t3237_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,0,5,3,4,2] [] [] t3237 = true := by
  decide +kernel
def t3236 : CertTree := (.dual 10000 [(556,p 0x172d072279a5922082),(555,p 0x172d072279a58e1882),(2222,p 0x1a59238a1082),(1111,p 0x1a59218c6)] [])
theorem t3236_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,5,0,3,4,2] [] [] t3236 = true := by
  decide +kernel
def t3235 : CertTree := (.dual 2 [(1,p 0x133c739869248a1082)] [])
theorem t3235_ok : checkTreeNode 12 85 6 [1,0,0,0,0,5,0,0,3,4,2] [] [] t3235 = true := by
  decide +kernel
def t3234 : CertTree := (.dual 8 [(1,p 0x174cf1cc51a58e1882),(2,p 0x44f18c61238a1082),(1,p 0xf18c61218c6)] [])
theorem t3234_ok : checkTreeNode 12 85 6 [1,0,0,0,5,0,0,0,3,4,2] [] [] t3234 = true := by
  decide +kernel
def t3233 : CertTree := (.dual 2 [(1,p 0x133cf2c529048a1082)] [])
theorem t3233_ok : checkTreeNode 12 85 6 [1,0,0,5,0,0,0,0,3,4,2] [] [] t3233 = true := by
  decide +kernel
def t3232 : CertTree := (.dual 10001 [(833,p 0x174cf34b10830e1882),(834,p 0x173cf34b10830e1882),(1666,p 0x44f34b10840a1082),(3334,p 0x1e6962108)] [])
theorem t3232_ok : checkTreeNode 12 85 6 [1,0,5,0,0,0,0,0,3,4,2] [] [] t3232 = true := by
  decide +kernel
def t3231 : CertTree := (.conflictDup 0 2 9 11)
theorem t3231_ok : checkTreeNode 12 85 6 [1,5,0,0,0,0,0,0,3,4,2] [] [] t3231 = true := by
  decide +kernel
def t3230 : CertTree := (.dual 48 [(2,p 0x2eba689e6962882),(1,p 0x2e9a279a5922082),(2,p 0x2e8a279a4922082),(3,p 0x2289e69638e1882),(1,p 0x44f34b10840a1082)] [])
theorem t3230_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,0,0,3,4,2] [5] [] t3230 = true := by
  decide +kernel
def t3229 : CertTree := (.conflictDup 7 9 9 11)
theorem t3229_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,0,4,3,5,2] [] [] t3229 = true := by
  decide +kernel
def t3228 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d472689e6962882),(1,p 0x2e5a922d482279a5922082),(2,p 0x2e5a922d482279a4922082),(3,p 0x172d491e69638e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t3228_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,5,4,3,0,2] [] [] t3228 = true := by
  decide +kernel
def t3227 : CertTree := (.dual 10002 [(333,p 0x5cb5245a904c939889a6922082),(667,p 0x5cb5245a904c839879a5922082),(667,p 0x5cb5245a904c839869a48e1882),(666,p 0x14a50a1082)] [])
theorem t3227_ok : checkTreeNode 12 85 6 [1,0,0,0,0,5,0,4,3,0,2] [] [] t3227 = true := by
  decide +kernel
def t3226 : CertTree := (.dual 10003 [(435,p 0x5cb5245a905d324c51a6962882),(435,p 0x5cb5245a904d11cc51a5922082),(652,p 0x5cb5245a904cf18c51a48e1882),(435,p 0x18c60a1082),(217,p 0xa1082)] [])
theorem t3226_ok : checkTreeNode 12 85 6 [1,0,0,0,5,0,0,4,3,0,2] [] [] t3226 = true := by
  decide +kernel
def t3225 : CertTree := (.dual 10001 [(229,p 0x5cb5245a905d34c82906962882),(321,p 0x5cb5245a905533c62905922082),(505,p 0x5cb5245a904d13462905922082),(482,p 0x5cb5245a904cf34629048e1882),(550,p 0xd14a50a1082),(92,p 0x14a50a1082)] [])
theorem t3225_ok : checkTreeNode 12 85 6 [1,0,0,5,0,0,0,4,3,0,2] [] [] t3225 = true := by
  decide +kernel
def t3224 : CertTree := (.dual 10000 [(333,p 0x5cb5245a905d34cd1883162882),(334,p 0x5cb5245a904d33cd1483122082),(500,p 0x5cb5245a904d13cd1483122082),(166,p 0x5cb5245a904cf34b10830e1882),(334,p 0xb96a48f34d10840e1882),(166,p 0xd14a50a1082)] [])
theorem t3224_ok : checkTreeNode 12 85 6 [1,0,5,0,0,0,0,4,3,0,2] [] [] t3224 = true := by
  decide +kernel
def t3223 : CertTree := (.dual 10002 [(1111,p 0x5cb5245a904d33cd2c418820c2),(556,p 0x5cb5245a904cf34d24318818c2),(1111,p 0x294a)] [])
theorem t3223_ok : checkTreeNode 12 85 6 [1,5,0,0,0,0,0,4,3,0,2] [] [] t3223 = true := by
  decide +kernel
def t3222 : CertTree := (.dual 48 [(2,p 0xb96a48b520ba689e6962882),(1,p 0xb96a48b5209a279a5922082),(2,p 0xb96a48b5208a279a4922082),(3,p 0x5cb52489e69638e1882),(1,p 0x16a50f34b10840a1082)] [])
theorem t3222_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,0,4,3,0,2] [5] [] t3222 = true := by
  decide +kernel
def t3172 : CertTree := (.conflictDup 7 9 9 11)
theorem t3172_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,0,3,4,5,2] [] [] t3172 = true := by
  decide +kernel
def t3171 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d472689e6962882),(1,p 0x2e5a922d482279a5922082),(2,p 0x2e5a922d482279a4922082),(3,p 0x172d491e69638e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t3171_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,5,3,4,0,2] [] [] t3171 = true := by
  decide +kernel
def t3170 : CertTree := (.dual 10002 [(333,p 0x5cb5245a904c939889a6922082),(667,p 0x5cb5245a904c839879a5922082),(667,p 0x5cb5245a904c839869a48e1882),(666,p 0x14a50a1082)] [])
theorem t3170_ok : checkTreeNode 12 85 6 [1,0,0,0,0,5,0,3,4,0,2] [] [] t3170 = true := by
  decide +kernel
def t3169 : CertTree := (.branch false t8404 [(1,t8405),(2,t8406),(3,t8407),(5,t8408),(6,t8409),(9,t8410)])
theorem t3169_ok : checkTreeNode 12 85 6 [1,0,0,0,5,0,0,3,4,0,2] [] [] t3169 = true := by
  dsimp only [t3169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8404_ok,t8405_ok,t8406_ok,t8407_ok,t8408_ok,t8409_ok,t8410_ok]
  decide +kernel
def t3168 : CertTree := (.dual 9998 [(270,p 0x5cb5245a905d34c82906962882),(135,p 0x5cb5245a905533c62905922082),(676,p 0x5cb5245a904d13462905922082),(405,p 0x5cb5245a904d134629048e1882),(406,p 0x14a50d14a50a1082),(270,p 0x14a50a1082)] [])
theorem t3168_ok : checkTreeNode 12 85 6 [1,0,0,5,0,0,0,3,4,0,2] [] [] t3168 = true := by
  decide +kernel
def t3167 : CertTree := (.dual 10000 [(333,p 0x5cb5245a905d34cd1883162882),(334,p 0x5cb5245a904d33cd1483122082),(500,p 0x5cb5245a904d13cd1483122082),(166,p 0x5cb5245a904cf34b10830e1882),(334,p 0xb96a48f34d10840e1882),(166,p 0xd14a50a1082)] [])
theorem t3167_ok : checkTreeNode 12 85 6 [1,0,5,0,0,0,0,3,4,0,2] [] [] t3167 = true := by
  decide +kernel
def t3166 : CertTree := (.dual 10002 [(1111,p 0x5cb5245a904d33cd2c418820c2),(556,p 0x5cb5245a904cf34d24318818c2),(1111,p 0x294a)] [])
theorem t3166_ok : checkTreeNode 12 85 6 [1,5,0,0,0,0,0,3,4,0,2] [] [] t3166 = true := by
  decide +kernel
def t3165 : CertTree := (.dual 48 [(2,p 0xb96a48b520ba689e6962882),(1,p 0xb96a48b5209a279a5922082),(2,p 0xb96a48b5208a279a4922082),(3,p 0x5cb52489e69638e1882),(1,p 0x16a50f34b10840a1082)] [])
theorem t3165_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,0,3,4,0,2] [5] [] t3165 = true := by
  decide +kernel
def t2969 : CertTree := (.conflictDup 3 5 9 11)
theorem t2969_ok : checkTreeNode 12 85 6 [1,0,0,4,3,0,0,0,0,5,2] [] [] t2969 = true := by
  decide +kernel
def t2968 : CertTree := (.branch false t7662 [(1,t7663),(2,t7664),(5,t7665),(6,t7666),(7,t7667),(9,t7668)])
theorem t2968_ok : checkTreeNode 12 85 6 [1,0,0,4,3,0,0,0,5,0,2] [] [] t2968 = true := by
  dsimp only [t2968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7662_ok,t7663_ok,t7664_ok,t7665_ok,t7666_ok,t7667_ok,t7668_ok]
  decide +kernel
def t2967 : CertTree := (.dual 10 [(1,p 0x5d72d282e89062873106962882),(1,p 0x2e4a5218c60a1082)] [])
theorem t2967_ok : checkTreeNode 12 85 6 [1,0,0,4,3,0,0,5,0,0,2] [] [] t2967 = true := by
  decide +kernel
def t2966 : CertTree := (.dual 10002 [(370,p 0x5d75cb41c99062883107962882),(124,p 0x5d75cb41c89062883107962882),(370,p 0x5d75cb41c89062873106962882),(124,p 0x5d74c941c78e62873105922082),(61,p 0x2e52521cc60a1082),(1111,p 0x1725290a1082)] [])
theorem t2966_ok : checkTreeNode 12 85 6 [1,0,0,4,3,0,5,0,0,0,2] [] [] t2966 = true := by
  decide +kernel
def t2965 : CertTree := (.dual 9999 [(279,p 0x5d75d728e612728939079e3882),(199,p 0x5d75d724e610728839069a3082),(20,p 0x5d75d324e610728839069a3082),(199,p 0x5d75d324e61072873906962882),(598,p 0x5d744739c48a1082),(836,p 0x5d321080a1082)] [])
theorem t2965_ok : checkTreeNode 12 85 6 [1,0,0,4,3,5,0,0,0,0,2] [] [] t2965 = true := by
  decide +kernel
def t2964 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398818c3162882),(1,p 0x2ebae9a2398a18c4122082),(2,p 0x2ebae8a2398a18c4122082),(3,p 0x175d144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t2964_ok : checkTreeNode 12 85 6 [1,0,5,4,3,0,0,0,0,0,2] [] [] t2964 = true := by
  decide +kernel
def t2963 : CertTree := (.dual 10003 [(526,p 0x5d75d5448314398834518828c2),(527,p 0x5d75d344731439882c518828c2),(1579,p 0xba689e318c),(526,p 0x4a52)] [])
theorem t2963_ok : checkTreeNode 12 85 6 [1,5,0,4,3,0,0,0,0,0,2] [] [] t2963 = true := by
  decide +kernel
def t2962 : CertTree := (.dual 48 [(2,p 0xbaebae99062873106962882),(1,p 0xbaeba688e62863105922082),(2,p 0xbaeba288e62863104922082),(3,p 0x5d74513c631438e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t2962_ok : checkTreeNode 12 85 6 [1,0,0,4,3,0,0,0,0,0,2] [5] [] t2962 = true := by
  decide +kernel
def t2912 : CertTree := (.conflictDup 3 5 9 11)
theorem t2912_ok : checkTreeNode 12 85 6 [1,0,0,3,4,0,0,0,0,5,2] [] [] t2912 = true := by
  decide +kernel
def t2911 : CertTree := (.branch false t7454 [(1,t7455),(2,t7456),(5,t7457),(6,t7458),(7,t7459),(9,t7460)])
theorem t2911_ok : checkTreeNode 12 85 6 [1,0,0,3,4,0,0,0,5,0,2] [] [] t2911 = true := by
  dsimp only [t2911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7454_ok,t7455_ok,t7456_ok,t7457_ok,t7458_ok,t7459_ok,t7460_ok]
  decide +kernel
def t2910 : CertTree := (.dual 10 [(1,p 0x5d72d282e89062873106962882),(1,p 0x2e4a5218c60a1082)] [])
theorem t2910_ok : checkTreeNode 12 85 6 [1,0,0,3,4,0,0,5,0,0,2] [] [] t2910 = true := by
  decide +kernel
def t2909 : CertTree := (.dual 10002 [(370,p 0x5d75cb41c99062883107962882),(124,p 0x5d75cb41c89062883107962882),(370,p 0x5d75cb41c89062873106962882),(124,p 0x5d74c941c78e62873105922082),(61,p 0x2e52521cc60a1082),(1111,p 0x1725290a1082)] [])
theorem t2909_ok : checkTreeNode 12 85 6 [1,0,0,3,4,0,5,0,0,0,2] [] [] t2909 = true := by
  decide +kernel
def t2908 : CertTree := (.dual 9999 [(279,p 0x5d75d728e612728939079e3882),(199,p 0x5d75d724e610728839069a3082),(20,p 0x5d75d324e610728839069a3082),(199,p 0x5d75d324e61072873906962882),(598,p 0x5d744739c48a1082),(836,p 0x5d321080a1082)] [])
theorem t2908_ok : checkTreeNode 12 85 6 [1,0,0,3,4,5,0,0,0,0,2] [] [] t2908 = true := by
  decide +kernel
def t2907 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398818c3162882),(1,p 0x2ebae9a2398a18c4122082),(2,p 0x2ebae8a2398a18c4122082),(3,p 0x175d144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t2907_ok : checkTreeNode 12 85 6 [1,0,5,3,4,0,0,0,0,0,2] [] [] t2907 = true := by
  decide +kernel
def t2906 : CertTree := (.dual 10000 [(89,p 0x5d75d74c8314418834618830c2),(90,p 0x5d75d74c8314418834518828c2),(892,p 0x5d75d344731439882c518828c2),(1608,p 0xba689e318c)] [])
theorem t2906_ok : checkTreeNode 12 85 6 [1,5,0,3,4,0,0,0,0,0,2] [] [] t2906 = true := by
  decide +kernel
def t2905 : CertTree := (.dual 48 [(2,p 0xbaebae99062873106962882),(1,p 0xbaeba688e62863105922082),(2,p 0xbaeba288e62863104922082),(3,p 0x5d74513c631438e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t2905_ok : checkTreeNode 12 85 6 [1,0,0,3,4,0,0,0,0,0,2] [5] [] t2905 = true := by
  decide +kernel
def t2904 : CertTree := (.conflictDup 2 4 9 11)
theorem t2904_ok : checkTreeNode 12 85 6 [1,0,4,3,0,0,0,0,0,5,2] [] [] t2904 = true := by
  decide +kernel
def t2903 : CertTree := (.dual 10003 [(252,p 0x5cb524bae99e39481ca3162882),(151,p 0x5cb524ba689e394818a3122082),(889,p 0x5cb524ba689e314814a3122082),(101,p 0x5cb52499e79a294814a3122082),(285,p 0x2e5a923cf14a50e1882),(67,p 0x1729491e318c)] [])
theorem t2903_ok : checkTreeNode 12 85 6 [1,0,4,3,0,0,0,0,5,0,2] [] [] t2903 = true := by
  decide +kernel
def t2902 : CertTree := (.dual 9999 [(274,p 0x5d72d282e9a241481ca3162882),(274,p 0x5d72d282689e314818a3122082),(411,p 0x5d72d282689a314814a3122082),(616,p 0x5d725282289a294814a3122082),(274,p 0x2d4a1e318c)] [])
theorem t2902_ok : checkTreeNode 12 85 6 [1,0,4,3,0,0,0,5,0,0,2] [] [] t2902 = true := by
  decide +kernel
def t2901 : CertTree := (.branch false t7447 [(1,t7448),(4,t7449),(5,t7450),(7,t7451),(8,t7452),(9,t7453)])
theorem t2901_ok : checkTreeNode 12 85 6 [1,0,4,3,0,0,5,0,0,0,2] [] [] t2901 = true := by
  dsimp only [t2901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7447_ok,t7448_ok,t7449_ok,t7450_ok,t7451_ok,t7452_ok,t7453_ok]
  decide +kernel
def t2900 : CertTree := (.dual 10002 [(417,p 0x5d75d320e61e314818a3122082),(416,p 0x5d75d320e61e314814a3122082),(417,p 0x5d755320e61e314814a3122082),(417,p 0x5d74d120e61a314814a3122082),(625,p 0xb52839ce)] [])
theorem t2900_ok : checkTreeNode 12 85 6 [1,0,4,3,0,5,0,0,0,0,2] [] [] t2900 = true := by
  decide +kernel
def t2899 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398818c3162882),(1,p 0x2ebae9a2398a18c4122082),(2,p 0x2ebae8a2398a18c4122082),(3,p 0x175d144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t2899_ok : checkTreeNode 12 85 6 [1,0,4,3,5,0,0,0,0,0,2] [] [] t2899 = true := by
  decide +kernel
def t2898 : CertTree := (.dual 48 [(2,p 0x5d75d74d11ca40c51852882942),(1,p 0x175d74d13c62902946),(2,p 0xbaeba289e3148),(3,p 0xbae8a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t2898_ok : checkTreeNode 12 85 6 [1,5,4,3,0,0,0,0,0,0,2] [] [] t2898 = true := by
  decide +kernel
def t2897 : CertTree := (.dual 48 [(2,p 0xbaebae9a2394818a3162882),(1,p 0xbaeba689e314814a3122082),(2,p 0x5d75d144f18a4122082),(3,p 0x5d74513cd14a40e1882),(1,p 0x16a5113cd14a50a1082)] [])
theorem t2897_ok : checkTreeNode 12 85 6 [1,0,4,3,0,0,0,0,0,0,2] [5] [] t2897 = true := by
  decide +kernel
def t939 : CertTree := (.dual 48 [(2,p 0x175d75d344729068a310b),(1,p 0x175d74d13c62905883109),(2,p 0x175d74513c62904883109),(3,p 0x175d144f3452903863107),(1,p 0xb52889e68a5285),(15,p 0x3)] [])
theorem t939_ok : checkTreeNode 12 85 5 [0,1,0,2,0,0,0,0,0,0,3] [4] [] t939 = true := by
  decide +kernel
def t930 : CertTree := (.dual 40 [(2,p 0x2ebaeba689e68a41852082902),(1,p 0x2ebaeba689e68a41842082102),(3,p 0x2ebae9a289e58841842082102),(1,p 0xbae9a689e314a),(4,p 0xbae9a279a294a)] [])
theorem t930_ok : checkTreeNode 12 85 5 [2,1,4,0,0,0,0,0,0,0,0] [] [] t930 = true := by
  decide +kernel
def t929 : CertTree := (.dual 48 [(2,p 0x5d75d75d344f34518828c2),(1,p 0x5d75d74d13cd2c418820c2),(2,p 0x5d75d74513cd24418820c2),(3,p 0x5d75d144f34b1c318818c2),(1,p 0x5cb52889e6962108),(15,p 0x5ad6)] [])
theorem t929_ok : checkTreeNode 12 85 5 [2,1,0,0,0,0,0,0,0,0,0] [4] [] t929 = true := by
  decide +kernel
def t928 : CertTree := (.advance 9 11 t3244)
theorem t928_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,0,0,4,3,2] [] [] t928 = true := by
  dsimp only [t928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3244_ok]
  decide +kernel
def t921 : CertTree := (.conflictDup 0 2 9 11)
theorem t921_ok : checkTreeNode 12 85 5 [1,4,0,0,0,0,0,0,0,3,2] [] [] t921 = true := by
  decide +kernel
def t920 : CertTree := (.dual 48 [(2,p 0xbaeba689e6962882),(1,p 0xbae9a279a5922082),(2,p 0xbae8a279a4922082),(3,p 0xba289e69638e1882),(1,p 0x44f34b10840a1082)] [])
theorem t920_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,0,0,0,3,2] [4] [] t920 = true := by
  decide +kernel
def t919 : CertTree := (.branch false t3230 [(1,t3231),(2,t3232),(3,t3233),(4,t3234),(5,t3235),(6,t3236),(7,t3237)])
theorem t919_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,0,0,3,4,2] [] [] t919 = true := by
  dsimp only [t919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3230_ok,t3231_ok,t3232_ok,t3233_ok,t3234_ok,t3235_ok,t3236_ok,t3237_ok]
  decide +kernel
def t918 : CertTree := (.branch false t3222 [(1,t3223),(2,t3224),(3,t3225),(4,t3226),(5,t3227),(6,t3228),(9,t3229)])
theorem t918_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,0,4,3,0,2] [] [] t918 = true := by
  dsimp only [t918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3222_ok,t3223_ok,t3224_ok,t3225_ok,t3226_ok,t3227_ok,t3228_ok,t3229_ok]
  decide +kernel
def t911 : CertTree := (.dual 48 [(2,p 0x172d492eba689e6962882),(1,p 0x172d492e9a279a5922082),(2,p 0x172d492e8a279a4922082),(3,p 0x172d492289e69638e1882),(1,p 0x5a9444f34b10840a1082)] [])
theorem t911_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,0,0,3,0,2] [4] [] t911 = true := by
  decide +kernel
def t909 : CertTree := (.branch false t3165 [(1,t3166),(2,t3167),(3,t3168),(4,t3169),(5,t3170),(6,t3171),(9,t3172)])
theorem t909_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,0,3,4,0,2] [] [] t909 = true := by
  dsimp only [t909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3165_ok,t3166_ok,t3167_ok,t3168_ok,t3169_ok,t3170_ok,t3171_ok,t3172_ok]
  decide +kernel
def t902 : CertTree := (.dual 48 [(2,p 0x175cb4a0ba689e6962882),(1,p 0x175cb4a09a279a5922082),(2,p 0x175cb4a08a279a4922082),(3,p 0x5cb4a489e69638e1882),(1,p 0x16a50f34b10840a1082)] [])
theorem t902_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,0,3,0,0,2] [4] [] t902 = true := by
  decide +kernel
def t893 : CertTree := (.dual 48 [(2,p 0x175d72d072689e6962882),(1,p 0x175d725072279a5922082),(2,p 0x175d721072279a4922082),(3,p 0x175d121071e69638e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t893_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,3,0,0,0,2] [4] [] t893 = true := by
  decide +kernel
def t884 : CertTree := (.dual 48 [(2,p 0x175d75c939889e6962882),(1,p 0x175d74c839879a5922082),(2,p 0x175d744839879a4922082),(3,p 0x175d144739869638e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t884_ok : checkTreeNode 12 85 5 [1,0,0,0,0,3,0,0,0,0,2] [4] [] t884 = true := by
  decide +kernel
def t878 : CertTree := (.branch false t2962 [(1,t2963),(2,t2964),(5,t2965),(6,t2966),(7,t2967),(8,t2968),(9,t2969)])
theorem t878_ok : checkTreeNode 12 85 5 [1,0,0,4,3,0,0,0,0,0,2] [] [] t878 = true := by
  dsimp only [t878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2962_ok,t2963_ok,t2964_ok,t2965_ok,t2966_ok,t2967_ok,t2968_ok,t2969_ok]
  decide +kernel
def t875 : CertTree := (.dual 48 [(2,p 0x175d75d320c51e6962882),(1,p 0x175d74d11cc51a5922082),(2,p 0x175d74511cc51a4922082),(3,p 0x175d144f18c51638e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t875_ok : checkTreeNode 12 85 5 [1,0,0,0,3,0,0,0,0,0,2] [4] [] t875 = true := by
  decide +kernel
def t869 : CertTree := (.branch false t2905 [(1,t2906),(2,t2907),(5,t2908),(6,t2909),(7,t2910),(8,t2911),(9,t2912)])
theorem t869_ok : checkTreeNode 12 85 5 [1,0,0,3,4,0,0,0,0,0,2] [] [] t869 = true := by
  dsimp only [t869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2905_ok,t2906_ok,t2907_ok,t2908_ok,t2909_ok,t2910_ok,t2911_ok,t2912_ok]
  decide +kernel
def t868 : CertTree := (.branch false t2897 [(1,t2898),(4,t2899),(5,t2900),(6,t2901),(7,t2902),(8,t2903),(9,t2904)])
theorem t868_ok : checkTreeNode 12 85 5 [1,0,4,3,0,0,0,0,0,0,2] [] [] t868 = true := by
  dsimp only [t868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2897_ok,t2898_ok,t2899_ok,t2900_ok,t2901_ok,t2902_ok,t2903_ok,t2904_ok]
  decide +kernel
def t866 : CertTree := (.dual 48 [(2,p 0x175d75d34472906962882),(1,p 0x175d74d13c62905922082),(2,p 0x175d74513c62904922082),(3,p 0x175d144f34529038e1882),(1,p 0x16a5113cd14a50a1082)] [])
theorem t866_ok : checkTreeNode 12 85 5 [1,0,0,3,0,0,0,0,0,0,2] [4] [] t866 = true := by
  decide +kernel
end Pure12L85
