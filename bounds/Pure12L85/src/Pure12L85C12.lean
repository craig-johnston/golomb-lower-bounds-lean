import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208462 : CertTree := (.conflictDup 5 7 8 10)
theorem t208462_ok : checkTreeNode 12 85 16 [1,10,3,0,6,2,15,7,12,5,4] [] [] t208462 = true := by
  decide +kernel
def t208461 : CertTree := (.conflictDup 3 5 8 11)
theorem t208461_ok : checkTreeNode 12 85 16 [1,10,3,15,6,2,0,7,12,5,4] [] [] t208461 = true := by
  decide +kernel
def t208460 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t208460_ok : checkTreeNode 12 85 16 [1,10,3,0,6,2,0,7,12,5,4] [15] [] t208460 = true := by
  decide +kernel
def t202333 : CertTree := (.branch false t208460 [(3,t208461),(6,t208462)])
theorem t202333_ok : checkTreeNode 12 85 15 [1,10,3,0,6,2,0,7,12,5,4] [] [] t202333 = true := by
  dsimp only [t202333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208460_ok,t208461_ok,t208462_ok]
  decide +kernel
def t188439 : CertTree := (.dual 2 [(1,p 0xf1ce6122106)] [])
theorem t188439_ok : checkTreeNode 12 85 14 [1,7,3,0,12,2,0,6,13,5,4] [] [] t188439 = true := by
  decide +kernel
def t188438 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t188438_ok : checkTreeNode 12 85 14 [1,7,3,0,12,2,13,6,0,5,4] [] [] t188438 = true := by
  decide +kernel
def t188437 : CertTree := (.dual 5 [(1,p 0x2e525044839839ca)] [])
theorem t188437_ok : checkTreeNode 12 85 14 [1,7,3,13,12,2,0,6,0,5,4] [] [] t188437 = true := by
  decide +kernel
def t188436 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t188436_ok : checkTreeNode 12 85 14 [1,7,3,0,12,2,0,6,0,5,4] [13] [] t188436 = true := by
  decide +kernel
def t188435 : CertTree := (.advance 0 3 t202333)
theorem t188435_ok : checkTreeNode 12 85 14 [1,10,3,0,6,2,0,7,12,5,4] [] [] t188435 = true := by
  dsimp only [t188435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202333_ok]
  decide +kernel
def t161433 : CertTree := (.dual 10000 [(1667,p 0x111ce61a48841842082102),(1666,p 0x4473986922106)] [])
theorem t161433_ok : checkTreeNode 12 85 13 [1,7,3,0,0,2,0,6,12,5,4] [] [] t161433 = true := by
  decide +kernel
def t161432 : CertTree := (.dual 10000 [(3333,p 0x5494a06922106),(3334,p 0x162108)] [])
theorem t161432_ok : checkTreeNode 12 85 13 [1,7,3,0,0,2,12,6,0,5,4] [] [] t161432 = true := by
  decide +kernel
def t161431 : CertTree := (.branch false t188436 [(3,t188437),(6,t188438),(8,t188439)])
theorem t161431_ok : checkTreeNode 12 85 13 [1,7,3,0,12,2,0,6,0,5,4] [] [] t161431 = true := by
  dsimp only [t161431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188436_ok,t188437_ok,t188438_ok,t188439_ok]
  decide +kernel
def t161430 : CertTree := (.dual 10002 [(667,p 0x172d282241cc3c62903146),(1333,p 0xb92941120e61a2948),(667,p 0x4a523c7398314a)] [])
theorem t161430_ok : checkTreeNode 12 85 13 [1,7,3,12,0,2,0,6,0,5,4] [] [] t161430 = true := by
  decide +kernel
def t161429 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t161429_ok : checkTreeNode 12 85 13 [1,7,3,0,0,2,0,6,0,5,4] [12] [] t161429 = true := by
  decide +kernel
def t161428 : CertTree := (.advance 1 3 t188435)
theorem t161428_ok : checkTreeNode 12 85 13 [1,10,3,0,6,2,0,7,12,5,4] [] [] t161428 = true := by
  dsimp only [t161428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188435_ok]
  decide +kernel
def t161427 : CertTree := (.conflictDup 0 3 5 7)
theorem t161427_ok : checkTreeNode 12 85 13 [1,10,3,0,6,2,12,7,0,5,4] [] [] t161427 = true := by
  decide +kernel
def t161426 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t161426_ok : checkTreeNode 12 85 13 [1,10,3,12,6,2,0,7,0,5,4] [] [] t161426 = true := by
  decide +kernel
def t161425 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161425_ok : checkTreeNode 12 85 13 [1,10,3,0,6,2,0,7,0,5,4] [12] [] t161425 = true := by
  decide +kernel
def t123180 : CertTree := (.branch false t161429 [(3,t161430),(4,t161431),(6,t161432),(8,t161433)])
theorem t123180_ok : checkTreeNode 12 85 12 [1,7,3,0,0,2,0,6,0,5,4] [] [] t123180 = true := by
  dsimp only [t123180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161429_ok,t161430_ok,t161431_ok,t161432_ok,t161433_ok]
  decide +kernel
def t123179 : CertTree := (.branch false t161425 [(3,t161426),(6,t161427),(8,t161428)])
theorem t123179_ok : checkTreeNode 12 85 12 [1,10,3,0,6,2,0,7,0,5,4] [] [] t123179 = true := by
  dsimp only [t123179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161425_ok,t161426_ok,t161427_ok,t161428_ok]
  decide +kernel
def t86238 : CertTree := (.advance 0 3 t123180)
theorem t86238_ok : checkTreeNode 12 85 11 [1,7,3,0,0,2,0,6,0,5,4] [] [] t86238 = true := by
  dsimp only [t86238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123180_ok]
  decide +kernel
def t86237 : CertTree := (.dual 6 [(1,p 0x1120e610728d18830e1882)] [])
theorem t86237_ok : checkTreeNode 12 85 11 [1,0,3,0,6,2,0,7,10,5,4] [] [] t86237 = true := by
  decide +kernel
def t86236 : CertTree := (.dual 21 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb96940d14830e1882)] [])
theorem t86236_ok : checkTreeNode 12 85 11 [1,0,3,0,6,2,10,7,0,5,4] [] [] t86236 = true := by
  decide +kernel
def t86235 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t86235_ok : checkTreeNode 12 85 11 [1,0,3,10,6,2,0,7,0,5,4] [] [] t86235 = true := by
  decide +kernel
def t86234 : CertTree := (.advance 0 2 t123179)
theorem t86234_ok : checkTreeNode 12 85 11 [1,10,3,0,6,2,0,7,0,5,4] [] [] t86234 = true := by
  dsimp only [t86234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123179_ok]
  decide +kernel
def t86233 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t86233_ok : checkTreeNode 12 85 11 [1,0,3,0,6,2,0,7,0,5,4] [10] [] t86233 = true := by
  decide +kernel
def t50439 : CertTree := (.dual 10004 [(335,p 0x5cb41c5a0c5513c718838c2),(251,p 0x5cb41c5a0c44f34418820c2),(460,p 0x44841c420c3c924318818c2),(1130,p 0x1218c6)] [])
theorem t50439_ok : checkTreeNode 12 85 10 [1,7,0,0,0,2,3,0,9,6,4] [] [] t50439 = true := by
  decide +kernel
def t50438 : CertTree := (.dual 9999 [(1000,p 0xb94940949c4a4c44f24418820c2),(333,p 0xb94940949c4a4c3cd24418820c2),(667,p 0x4a523491c318818c2)] [])
theorem t50438_ok : checkTreeNode 12 85 10 [1,7,0,0,0,2,3,9,0,6,4] [] [] t50438 = true := by
  decide +kernel
def t50437 : CertTree := (.dual 9997 [(370,p 0xbae5a0e29061482913c718838c2),(741,p 0x5d3210710830d1c318818c2),(741,p 0x2e890838b1c318818c2)] [])
theorem t50437_ok : checkTreeNode 12 85 10 [1,7,0,0,9,2,3,0,0,6,4] [] [] t50437 = true := by
  decide +kernel
def t50436 : CertTree := (.dual 2500 [(118,p 0xbae5a0e2d062641483c718838c2),(47,p 0xbae5a0e2d062239482c418820c2),(118,p 0x4c842018c6),(283,p 0x94a418c6)] [])
theorem t50436_ok : checkTreeNode 12 85 10 [1,7,0,9,0,2,3,0,0,6,4] [] [] t50436 = true := by
  decide +kernel
def t50435 : CertTree := (.dual 3 [(1,p 0x2e89083884187922106)] [])
theorem t50435_ok : checkTreeNode 12 85 10 [1,7,9,0,0,2,3,0,0,6,4] [] [] t50435 = true := by
  decide +kernel
def t50434 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t50434_ok : checkTreeNode 12 85 10 [1,7,0,0,0,2,3,0,0,6,4] [9] [] t50434 = true := by
  decide +kernel
def t50395 : CertTree := (.advance 1 3 t86238)
theorem t50395_ok : checkTreeNode 12 85 10 [1,7,3,0,0,2,0,6,0,5,4] [] [] t50395 = true := by
  dsimp only [t50395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86238_ok]
  decide +kernel
def t50394 : CertTree := (.branch false t86233 [(1,t86234),(3,t86235),(6,t86236),(8,t86237)])
theorem t50394_ok : checkTreeNode 12 85 10 [1,0,3,0,6,2,0,7,0,5,4] [] [] t50394 = true := by
  dsimp only [t50394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86233_ok,t86234_ok,t86235_ok,t86236_ok,t86237_ok]
  decide +kernel
def t26248 : CertTree := (.branch false t50434 [(2,t50435),(3,t50436),(4,t50437),(7,t50438),(8,t50439)])
theorem t26248_ok : checkTreeNode 12 85 9 [1,7,0,0,0,2,3,0,0,6,4] [] [] t26248 = true := by
  dsimp only [t26248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50434_ok,t50435_ok,t50436_ok,t50437_ok,t50438_ok,t50439_ok]
  decide +kernel
def t26213 : CertTree := (.advance 9 11 t50395)
theorem t26213_ok : checkTreeNode 12 85 9 [1,7,3,0,0,2,0,6,0,5,4] [] [] t26213 = true := by
  dsimp only [t26213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50395_ok]
  decide +kernel
def t26212 : CertTree := (.advance 9 11 t50394)
theorem t26212_ok : checkTreeNode 12 85 9 [1,0,3,0,6,2,0,7,0,5,4] [] [] t26212 = true := by
  dsimp only [t26212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50394_ok]
  decide +kernel
def t26211 : CertTree := (.dual 9996 [(68,p 0x5d72ce614728f1c831a3082),(959,p 0x5d120e60e728d18830e1882),(480,p 0x54f1ce60e728d14830e1882),(890,p 0x133c739839ca10840e1882)] [])
theorem t26211_ok : checkTreeNode 12 85 9 [1,0,3,0,5,2,0,0,8,6,4] [] [] t26211 = true := by
  decide +kernel
def t26210 : CertTree := (.dual 10000 [(333,p 0xb9694172ce614728f1c831a3082),(667,p 0xb96941320e610728d1883122082),(667,p 0x25290e1882)] [])
theorem t26210_ok : checkTreeNode 12 85 9 [1,0,3,0,5,2,0,8,0,6,4] [] [] t26210 = true := by
  decide +kernel
def t26209 : CertTree := (.conflictDup 5 7 9 11)
theorem t26209_ok : checkTreeNode 12 85 9 [1,0,3,0,5,2,8,0,0,6,4] [] [] t26209 = true := by
  decide +kernel
def t26208 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t26208_ok : checkTreeNode 12 85 9 [1,0,3,8,5,2,0,0,0,6,4] [] [] t26208 = true := by
  decide +kernel
def t26207 : CertTree := (.dual 10001 [(185,p 0xbae992730839478e41862083102),(556,p 0xbae990730839468c41852082902),(370,p 0x2e99e39cc1ce51a2906),(3148,p 0x9a239ce)] [])
theorem t26207_ok : checkTreeNode 12 85 9 [1,8,3,0,5,2,0,0,0,6,4] [] [] t26207 = true := by
  decide +kernel
def t26206 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t26206_ok : checkTreeNode 12 85 9 [1,0,3,0,5,2,0,0,0,6,4] [8] [] t26206 = true := by
  decide +kernel
def t12964 : CertTree := (.dual 9998 [(714,p 0xb96838b41889e7922082),(238,p 0x890838841879248e1882),(2143,p 0x59238a1082),(238,p 0x1238a1082)] [])
theorem t12964_ok : checkTreeNode 12 85 8 [1,0,0,0,0,2,3,0,7,6,4] [] [] t12964 = true := by
  decide +kernel
def t12963 : CertTree := (.conflictDup 6 8 9 11)
theorem t12963_ok : checkTreeNode 12 85 8 [1,0,0,0,0,2,3,7,0,6,4] [] [] t12963 = true := by
  decide +kernel
def t12962 : CertTree := (.dual 9998 [(294,p 0x175cb41c520c29052279a3082),(294,p 0x175ca41c4a0c25051e69a3082),(294,p 0x5d321071a38e1882),(294,p 0x1725081a38e1882),(883,p 0x4c842038a1082)] [])
theorem t12962_ok : checkTreeNode 12 85 8 [1,0,0,0,7,2,3,0,0,6,4] [] [] t12962 = true := by
  decide +kernel
def t12961 : CertTree := (.dual 10007 [(385,p 0x175cb41c5a0c4c829079e3882),(192,p 0x1754a41c4a0c3c72904922082),(385,p 0x1754941c4a0c3c62904922082),(769,p 0x94a438a1082)] [])
theorem t12961_ok : checkTreeNode 12 85 8 [1,0,0,7,0,2,3,0,0,6,4] [] [] t12961 = true := by
  decide +kernel
def t12960 : CertTree := (.dual 10006 [(313,p 0x175cb41c5a0c4d11c831e3882),(223,p 0x175cb41c5a0c44f1c83122082),(535,p 0x1744841c420c3c910830e1882),(268,p 0x1744841c420c34910830e1882),(849,p 0x4a5210840a1082)] [])
theorem t12960_ok : checkTreeNode 12 85 8 [1,0,7,0,0,2,3,0,0,6,4] [] [] t12960 = true := by
  decide +kernel
def t12959 : CertTree := (.advance 0 2 t26248)
theorem t12959_ok : checkTreeNode 12 85 8 [1,7,0,0,0,2,3,0,0,6,4] [] [] t12959 = true := by
  dsimp only [t12959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26248_ok]
  decide +kernel
def t12958 : CertTree := (.dual 48 [(2,p 0x2eb96838941889e6962882),(1,p 0x2eb92838841879a5922082),(2,p 0x2eb90838841879a4922082),(3,p 0x1744841c69638e1882),(1,p 0x10840b10840a1082)] [])
theorem t12958_ok : checkTreeNode 12 85 8 [1,0,0,0,0,2,3,0,0,6,4] [7] [] t12958 = true := by
  decide +kernel
def t12918 : CertTree := (.dual 10000 [(769,p 0x2641cc44d1883122082),(385,p 0x2241cc3cd1083122082),(384,p 0x2241cc3c910830e1882),(385,p 0x1e39cc34910830e1882)] [])
theorem t12918_ok : checkTreeNode 12 85 8 [1,0,3,0,0,2,0,6,7,5,4] [] [] t12918 = true := by
  decide +kernel
def t12917 : CertTree := (.conflictDup 5 7 9 11)
theorem t12917_ok : checkTreeNode 12 85 8 [1,0,3,0,0,2,7,6,0,5,4] [] [] t12917 = true := by
  decide +kernel
def t12916 : CertTree := (.conflictDup 4 6 9 11)
theorem t12916_ok : checkTreeNode 12 85 8 [1,0,3,0,7,2,0,6,0,5,4] [] [] t12916 = true := by
  decide +kernel
def t12915 : CertTree := (.dual 10002 [(1111,p 0xb96941320e61e314818a3122082),(556,p 0xb92941120e61a294814a3122082),(1111,p 0x39ce)] [])
theorem t12915_ok : checkTreeNode 12 85 8 [1,0,3,7,0,2,0,6,0,5,4] [] [] t12915 = true := by
  decide +kernel
def t12914 : CertTree := (.advance 0 2 t26213)
theorem t12914_ok : checkTreeNode 12 85 8 [1,7,3,0,0,2,0,6,0,5,4] [] [] t12914 = true := by
  dsimp only [t12914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26213_ok]
  decide +kernel
def t12913 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t12913_ok : checkTreeNode 12 85 8 [1,0,3,0,0,2,0,6,0,5,4] [7] [] t12913 = true := by
  decide +kernel
def t12912 : CertTree := (.dual 8 [(1,p 0x5d120e60e728d14830e1882),(1,p 0x4cf1ce60e728b10830e1882)] [])
theorem t12912_ok : checkTreeNode 12 85 8 [1,0,3,0,6,2,0,0,7,5,4] [] [] t12912 = true := by
  decide +kernel
def t12911 : CertTree := (.advance 4 6 t26212)
theorem t12911_ok : checkTreeNode 12 85 8 [1,0,3,0,6,2,0,7,0,5,4] [] [] t12911 = true := by
  dsimp only [t12911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26212_ok]
  decide +kernel
def t12910 : CertTree := (.conflictDup 5 7 9 11)
theorem t12910_ok : checkTreeNode 12 85 8 [1,0,3,0,6,2,7,0,0,5,4] [] [] t12910 = true := by
  decide +kernel
def t12909 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t12909_ok : checkTreeNode 12 85 8 [1,0,3,7,6,2,0,0,0,5,4] [] [] t12909 = true := by
  decide +kernel
def t12908 : CertTree := (.conflictDup 0 2 4 6)
theorem t12908_ok : checkTreeNode 12 85 8 [1,7,3,0,6,2,0,0,0,5,4] [] [] t12908 = true := by
  decide +kernel
def t12907 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t12907_ok : checkTreeNode 12 85 8 [1,0,3,0,6,2,0,0,0,5,4] [7] [] t12907 = true := by
  decide +kernel
def t12906 : CertTree := (.dual 10000 [(769,p 0x2641cc44d1883122082),(385,p 0x2241cc3cd1083122082),(384,p 0x2241cc3c910830e1882),(385,p 0x1e39cc34910830e1882)] [])
theorem t12906_ok : checkTreeNode 12 85 8 [1,0,3,0,0,2,0,5,7,6,4] [] [] t12906 = true := by
  decide +kernel
def t12905 : CertTree := (.dual 10001 [(189,p 0xb96940b49c5a4c4511c83162882),(660,p 0xb96940b49c4a4c44d1883122082),(1132,p 0x4a5234910830e1882)] [])
theorem t12905_ok : checkTreeNode 12 85 8 [1,0,3,0,0,2,7,5,0,6,4] [] [] t12905 = true := by
  decide +kernel
def t12904 : CertTree := (.dual 10001 [(1129,p 0xb96941320e610728d1883122082),(323,p 0xb94941120e60e728b10830e1882),(483,p 0x4a521ce70e1882)] [])
theorem t12904_ok : checkTreeNode 12 85 8 [1,0,3,0,7,2,0,5,0,6,4] [] [] t12904 = true := by
  decide +kernel
def t12903 : CertTree := (.conflictDup 2 4 9 11)
theorem t12903_ok : checkTreeNode 12 85 8 [1,0,3,7,0,2,0,5,0,6,4] [] [] t12903 = true := by
  decide +kernel
def t12902 : CertTree := (.conflictDup 1 3 9 11)
theorem t12902_ok : checkTreeNode 12 85 8 [1,7,3,0,0,2,0,5,0,6,4] [] [] t12902 = true := by
  decide +kernel
def t12901 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t12901_ok : checkTreeNode 12 85 8 [1,0,3,0,0,2,0,5,0,6,4] [7] [] t12901 = true := by
  decide +kernel
def t12900 : CertTree := (.branch false t26206 [(1,t26207),(3,t26208),(6,t26209),(7,t26210),(8,t26211)])
theorem t12900_ok : checkTreeNode 12 85 8 [1,0,3,0,5,2,0,0,0,6,4] [] [] t12900 = true := by
  dsimp only [t12900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26206_ok,t26207_ok,t26208_ok,t26209_ok,t26210_ok,t26211_ok]
  decide +kernel
def t12899 : CertTree := (.dual 10003 [(357,p 0x2e49cc44d1483122082),(1072,p 0x2641cc3cd1483122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t12899_ok : checkTreeNode 12 85 8 [1,0,3,0,0,2,0,6,7,4,5] [] [] t12899 = true := by
  decide +kernel
def t12898 : CertTree := (.conflictDup 5 7 9 11)
theorem t12898_ok : checkTreeNode 12 85 8 [1,0,3,0,0,2,7,6,0,4,5] [] [] t12898 = true := by
  decide +kernel
def t12897 : CertTree := (.conflictDup 4 6 9 11)
theorem t12897_ok : checkTreeNode 12 85 8 [1,0,3,0,7,2,0,6,0,4,5] [] [] t12897 = true := by
  decide +kernel
def t12896 : CertTree := (.dual 10002 [(1111,p 0xb96941320e61e314818a3122082),(556,p 0xb92941120e61a294814a3122082),(1111,p 0x39ce)] [])
theorem t12896_ok : checkTreeNode 12 85 8 [1,0,3,7,0,2,0,6,0,4,5] [] [] t12896 = true := by
  decide +kernel
def t12895 : CertTree := (.dual 4 [(1,p 0x2a4a503c73986922106),(1,p 0x4a523c73986922106)] [])
theorem t12895_ok : checkTreeNode 12 85 8 [1,7,3,0,0,2,0,6,0,4,5] [] [] t12895 = true := by
  decide +kernel
def t12894 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t12894_ok : checkTreeNode 12 85 8 [1,0,3,0,0,2,0,6,0,4,5] [7] [] t12894 = true := by
  decide +kernel
def t5662 : CertTree := (.branch false t12958 [(1,t12959),(2,t12960),(3,t12961),(4,t12962),(7,t12963),(8,t12964)])
theorem t5662_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,3,0,0,6,4] [] [] t5662 = true := by
  dsimp only [t5662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12958_ok,t12959_ok,t12960_ok,t12961_ok,t12962_ok,t12963_ok,t12964_ok]
  decide +kernel
def t5661 : CertTree := (.dual 10005 [(327,p 0x5cb524b96838b418aa279e3882),(390,p 0x5cb524b96838a41889e6922082),(93,p 0xb96a48842079238e1882),(841,p 0x2d4a1238a1082),(841,p 0xa52838a1082)] [])
theorem t5661_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,3,0,6,0,4] [] [] t5661 = true := by
  decide +kernel
def t5660 : CertTree := (.dual 9998 [(833,p 0x5d72d2816938b4988a27922082),(834,p 0x16a50b10840a1082)] [])
theorem t5660_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,3,6,0,0,4] [] [] t5660 = true := by
  decide +kernel
def t5659 : CertTree := (.dual 9998 [(294,p 0x5d75cb41c520c29052279a3082),(294,p 0x5d75ca41c4a0c25051e69a3082),(294,p 0x175d321071a38e1882),(294,p 0x5d725081a38e1882),(883,p 0x174c842038a1082),(882,p 0x5294)] [])
theorem t5659_ok : checkTreeNode 12 85 7 [1,0,0,0,6,2,3,0,0,0,4] [] [] t5659 = true := by
  decide +kernel
def t5658 : CertTree := (.dual 40 [(1,p 0x5d75cb41c520c44729079e3882),(4,p 0x5d754941c4a0c3c72904922082),(1,p 0x5c94a438a1082)] [])
theorem t5658_ok : checkTreeNode 12 85 7 [1,0,0,6,0,2,3,0,0,0,4] [] [] t5658 = true := by
  decide +kernel
def t5657 : CertTree := (.dual 10000 [(511,p 0x5d75cb41c5a0c44f1c831a3082),(57,p 0x5d75cb41c5a0c44f1483122082),(227,p 0x5d74c841c420c3c91083121882),(569,p 0x5d744841c420c3c910830e1882),(568,p 0x2e4a5210840a1082)] [])
theorem t5657_ok : checkTreeNode 12 85 7 [1,0,6,0,0,2,3,0,0,0,4] [] [] t5657 = true := by
  decide +kernel
def t5656 : CertTree := (.dual 10005 [(323,p 0x5d75cb41c5a0c4d13c718838c2),(430,p 0x5d754941c4a0c3cf24418820c2),(537,p 0x5d74c841c420c3c924318818c2),(430,p 0x1725291218c6),(215,p 0x2a4a52),(1398,p 0x5294)] [])
theorem t5656_ok : checkTreeNode 12 85 7 [1,6,0,0,0,2,3,0,0,0,4] [] [] t5656 = true := by
  decide +kernel
def t5655 : CertTree := (.dual 48 [(2,p 0xbaeb96838941889e6962882),(1,p 0xbaeb92838841879a5922082),(2,p 0xbaeb90838841879a4922082),(3,p 0x5d744841c69638e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t5655_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,3,0,0,0,4] [6] [] t5655 = true := by
  decide +kernel
def t5632 : CertTree := (.dual 10000 [(357,p 0xbae59cc4cf1c831a3082),(179,p 0xbaa49cc3cd1883122082),(178,p 0xba641cc3cd1883122082),(1072,p 0x99e39cc34910830e1882)] [])
theorem t5632_ok : checkTreeNode 12 85 7 [1,0,3,0,0,2,0,0,6,5,4] [] [] t5632 = true := by
  decide +kernel
def t5631 : CertTree := (.branch false t12913 [(1,t12914),(3,t12915),(4,t12916),(6,t12917),(8,t12918)])
theorem t5631_ok : checkTreeNode 12 85 7 [1,0,3,0,0,2,0,6,0,5,4] [] [] t5631 = true := by
  dsimp only [t5631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12913_ok,t12914_ok,t12915_ok,t12916_ok,t12917_ok,t12918_ok]
  decide +kernel
def t5630 : CertTree := (.dual 10006 [(556,p 0x175cb41c5a0c44f1c831a3082),(833,p 0x1744841c420c34910830e1882),(278,p 0x2e421034910830e1882)] [])
theorem t5630_ok : checkTreeNode 12 85 7 [1,0,3,0,0,2,6,0,0,5,4] [] [] t5630 = true := by
  decide +kernel
def t5629 : CertTree := (.branch false t12907 [(1,t12908),(3,t12909),(6,t12910),(7,t12911),(8,t12912)])
theorem t5629_ok : checkTreeNode 12 85 7 [1,0,3,0,6,2,0,0,0,5,4] [] [] t5629 = true := by
  dsimp only [t5629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12907_ok,t12908_ok,t12909_ok,t12910_ok,t12911_ok,t12912_ok]
  decide +kernel
def t5628 : CertTree := (.conflictDup 2 4 9 11)
theorem t5628_ok : checkTreeNode 12 85 7 [1,0,3,6,0,2,0,0,0,5,4] [] [] t5628 = true := by
  decide +kernel
def t5627 : CertTree := (.conflictDup 1 3 9 11)
theorem t5627_ok : checkTreeNode 12 85 7 [1,6,3,0,0,2,0,0,0,5,4] [] [] t5627 = true := by
  decide +kernel
def t5626 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t5626_ok : checkTreeNode 12 85 7 [1,0,3,0,0,2,0,0,0,5,4] [6] [] t5626 = true := by
  decide +kernel
def t5625 : CertTree := (.branch false t12901 [(1,t12902),(3,t12903),(4,t12904),(6,t12905),(8,t12906)])
theorem t5625_ok : checkTreeNode 12 85 7 [1,0,3,0,0,2,0,5,0,6,4] [] [] t5625 = true := by
  dsimp only [t5625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12901_ok,t12902_ok,t12903_ok,t12904_ok,t12905_ok,t12906_ok]
  decide +kernel
def t5624 : CertTree := (.dual 10002 [(280,p 0x2e5a922d482649cc44d1883122082),(1055,p 0x2e5a922d482641cc3cd1483122082),(187,p 0x2e5a922d482641cc3c910830e1882),(310,p 0xb52839ce18a50e1882),(249,p 0xa528294a)] [])
theorem t5624_ok : checkTreeNode 12 85 7 [1,0,3,0,0,2,0,5,6,0,4] [] [] t5624 = true := by
  decide +kernel
def t5623 : CertTree := (.dual 10006 [(455,p 0x2eb96940b49c5a4c4d11c831a3082),(1363,p 0xbaa4a5034910830e1882)] [])
theorem t5623_ok : checkTreeNode 12 85 7 [1,0,3,0,0,2,6,5,0,0,4] [] [] t5623 = true := by
  decide +kernel
def t5622 : CertTree := (.dual 16 [(2,p 0x2eb96941324e610728d1883122082),(1,p 0x2d4a0e1882)] [])
theorem t5622_ok : checkTreeNode 12 85 7 [1,0,3,0,6,2,0,5,0,0,4] [] [] t5622 = true := by
  decide +kernel
def t5621 : CertTree := (.dual 10000 [(84,p 0x2eb9694172ce622414820a31e3882),(64,p 0x2eb96941320e62239481ca31a3082),(1139,p 0x2eb96941320e61e314814a3122082),(63,p 0x2eb96941120e61e314814a3122082),(190,p 0x1725292241cc18a5122082)] [])
theorem t5621_ok : checkTreeNode 12 85 7 [1,0,3,6,0,2,0,5,0,0,4] [] [] t5621 = true := by
  decide +kernel
def t5620 : CertTree := (.dual 2 [(1,p 0xba64a503c73986922106)] [])
theorem t5620_ok : checkTreeNode 12 85 7 [1,6,3,0,0,2,0,5,0,0,4] [] [] t5620 = true := by
  decide +kernel
def t5619 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f1883162882),(1,p 0x5d72d282641cc3cd1483122082),(2,p 0x5d72d282241cc3cd1083122082),(3,p 0x5cb4a488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t5619_ok : checkTreeNode 12 85 7 [1,0,3,0,0,2,0,5,0,0,4] [6] [] t5619 = true := by
  decide +kernel
def t5618 : CertTree := (.advance 4 6 t12900)
theorem t5618_ok : checkTreeNode 12 85 7 [1,0,3,0,5,2,0,0,0,6,4] [] [] t5618 = true := by
  dsimp only [t5618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12900_ok]
  decide +kernel
def t5617 : CertTree := (.dual 10003 [(313,p 0x2e5a925d728e612728f1c831a3082),(312,p 0x2e5a925d320e610728d1883122082),(625,p 0x2e5a925511ce60e728d14830e1882),(312,p 0x2e5a924cf1ce60e1882),(313,p 0xb94a4911ce70e1882)] [])
theorem t5617_ok : checkTreeNode 12 85 7 [1,0,3,0,5,2,0,0,6,0,4] [] [] t5617 = true := by
  decide +kernel
def t5616 : CertTree := (.dual 10002 [(319,p 0x2eb96941524e612728f18831a3082),(107,p 0x2eb96941320e610728d1883162882),(957,p 0x2eb96941120e610728d14830e1882),(319,p 0x1725290a1082),(745,p 0x294a0a1082)] [])
theorem t5616_ok : checkTreeNode 12 85 7 [1,0,3,0,5,2,0,6,0,0,4] [] [] t5616 = true := by
  decide +kernel
def t5615 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d0614829120831e3882),(1250,p 0x2eba2420e14840e1882)] [])
theorem t5615_ok : checkTreeNode 12 85 7 [1,0,3,0,5,2,6,0,0,0,4] [] [] t5615 = true := by
  decide +kernel
def t5614 : CertTree := (.dual 48 [(2,p 0x175d75c939841ca1ce4162882),(1,p 0xbaeba641cc1ce5122082),(2,p 0xbaeba241cc1ce5122082),(3,p 0x5d74511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t5614_ok : checkTreeNode 12 85 7 [1,0,3,6,5,2,0,0,0,0,4] [] [] t5614 = true := by
  decide +kernel
def t5613 : CertTree := (.conflictDup 0 2 4 6)
theorem t5613_ok : checkTreeNode 12 85 7 [1,6,3,0,5,2,0,0,0,0,4] [] [] t5613 = true := by
  decide +kernel
def t5612 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f1883162882),(1,p 0x5d75d320e60e728d1483122082),(2,p 0x5d75d120e60e728d1083122082),(3,p 0xbae8a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t5612_ok : checkTreeNode 12 85 7 [1,0,3,0,5,2,0,0,0,0,4] [6] [] t5612 = true := by
  decide +kernel
def t5611 : CertTree := (.dual 9998 [(227,p 0xbae59cc44f1c83162882),(455,p 0xbaa41cc3cd1883122082),(454,p 0xaa239cc3cb14830e1882),(682,p 0x99e39cc34910830e1882),(227,p 0x89e39cc34910830e1882)] [])
theorem t5611_ok : checkTreeNode 12 85 7 [1,0,3,0,0,2,0,0,6,4,5] [] [] t5611 = true := by
  decide +kernel
def t5610 : CertTree := (.branch false t12894 [(1,t12895),(3,t12896),(4,t12897),(6,t12898),(8,t12899)])
theorem t5610_ok : checkTreeNode 12 85 7 [1,0,3,0,0,2,0,6,0,4,5] [] [] t5610 = true := by
  dsimp only [t5610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12894_ok,t12895_ok,t12896_ok,t12897_ok,t12898_ok,t12899_ok]
  decide +kernel
def t5609 : CertTree := (.dual 50 [(2,p 0x175cb41c5a0c44f1c831a3082),(1,p 0x175cb41c520c44f1c83122082),(3,p 0x1744841c420c34910830e1882),(3,p 0x2a421034910830e1882)] [])
theorem t5609_ok : checkTreeNode 12 85 7 [1,0,3,0,0,2,6,0,0,4,5] [] [] t5609 = true := by
  decide +kernel
def t5608 : CertTree := (.dual 10001 [(714,p 0x175d320e610728d1883122082),(715,p 0x1755120e60e728d14830e1882),(714,p 0x2a89e39cc10840e1882)] [])
theorem t5608_ok : checkTreeNode 12 85 7 [1,0,3,0,6,2,0,0,0,4,5] [] [] t5608 = true := by
  decide +kernel
def t5607 : CertTree := (.conflictDup 2 4 9 11)
theorem t5607_ok : checkTreeNode 12 85 7 [1,0,3,6,0,2,0,0,0,4,5] [] [] t5607 = true := by
  decide +kernel
def t5606 : CertTree := (.conflictDup 1 3 9 11)
theorem t5606_ok : checkTreeNode 12 85 7 [1,6,3,0,0,2,0,0,0,4,5] [] [] t5606 = true := by
  decide +kernel
def t5605 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t5605_ok : checkTreeNode 12 85 7 [1,0,3,0,0,2,0,0,0,4,5] [6] [] t5605 = true := by
  decide +kernel
def t2053 : CertTree := (.branch false t5655 [(1,t5656),(2,t5657),(3,t5658),(4,t5659),(7,t5660),(8,t5661),(9,t5662)])
theorem t2053_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,3,0,0,0,4] [] [] t2053 = true := by
  dsimp only [t2053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5655_ok,t5656_ok,t5657_ok,t5658_ok,t5659_ok,t5660_ok,t5661_ok,t5662_ok]
  decide +kernel
def t2036 : CertTree := (.branch false t5626 [(1,t5627),(3,t5628),(4,t5629),(6,t5630),(7,t5631),(8,t5632)])
theorem t2036_ok : checkTreeNode 12 85 6 [1,0,3,0,0,2,0,0,0,5,4] [] [] t2036 = true := by
  dsimp only [t2036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5626_ok,t5627_ok,t5628_ok,t5629_ok,t5630_ok,t5631_ok,t5632_ok]
  decide +kernel
def t2035 : CertTree := (.dual 10003 [(385,p 0x5cb524bae59cc4cf1c831a3082),(384,p 0x5cb524ba641cc3cd1483122082),(962,p 0x5cb52499e39cc34910830e1882)] [])
theorem t2035_ok : checkTreeNode 12 85 6 [1,0,3,0,0,2,0,0,5,0,4] [] [] t2035 = true := by
  decide +kernel
def t2034 : CertTree := (.branch false t5619 [(1,t5620),(3,t5621),(4,t5622),(6,t5623),(8,t5624),(9,t5625)])
theorem t2034_ok : checkTreeNode 12 85 6 [1,0,3,0,0,2,0,5,0,0,4] [] [] t2034 = true := by
  dsimp only [t2034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5619_ok,t5620_ok,t5621_ok,t5622_ok,t5623_ok,t5624_ok,t5625_ok]
  decide +kernel
def t2033 : CertTree := (.dual 10000 [(625,p 0x5d75cb41c520c44f1c83162882),(313,p 0x5d744841c420c3c910830e1882),(312,p 0x2eba2420e34910830e1882),(312,p 0x2eaa2420e34910830e1882),(313,p 0xbaa42102c910830e1882)] [])
theorem t2033_ok : checkTreeNode 12 85 6 [1,0,3,0,0,2,5,0,0,0,4] [] [] t2033 = true := by
  decide +kernel
def t2032 : CertTree := (.branch false t5612 [(1,t5613),(3,t5614),(6,t5615),(7,t5616),(8,t5617),(9,t5618)])
theorem t2032_ok : checkTreeNode 12 85 6 [1,0,3,0,5,2,0,0,0,0,4] [] [] t2032 = true := by
  dsimp only [t2032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5612_ok,t5613_ok,t5614_ok,t5615_ok,t5616_ok,t5617_ok,t5618_ok]
  decide +kernel
def t2031 : CertTree := (.dual 10003 [(455,p 0x5d75d320e61e394818a3122082),(454,p 0x5d75d320e61e314814a3122082),(455,p 0x5d755320e61e314814a3122082),(303,p 0x2eba2890730d14a4122082),(151,p 0xa52839ce)] [])
theorem t2031_ok : checkTreeNode 12 85 6 [1,0,3,5,0,2,0,0,0,0,4] [] [] t2031 = true := by
  decide +kernel
def t2030 : CertTree := (.dual 2 [(1,p 0x174d13c73986922106),(1,p 0x264210)] [])
theorem t2030_ok : checkTreeNode 12 85 6 [1,5,3,0,0,2,0,0,0,0,4] [] [] t2030 = true := by
  decide +kernel
def t2029 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f1883162882),(1,p 0xbaeba641cc3cd1483122082),(2,p 0xbaeba241cc3cd1083122082),(3,p 0x2eba288e730d14840e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t2029_ok : checkTreeNode 12 85 6 [1,0,3,0,0,2,0,0,0,0,4] [5] [] t2029 = true := by
  decide +kernel
def t2028 : CertTree := (.branch false t5605 [(1,t5606),(3,t5607),(4,t5608),(6,t5609),(7,t5610),(8,t5611)])
theorem t2028_ok : checkTreeNode 12 85 6 [1,0,3,0,0,2,0,0,0,4,5] [] [] t2028 = true := by
  dsimp only [t2028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5605_ok,t5606_ok,t5607_ok,t5608_ok,t5609_ok,t5610_ok,t5611_ok]
  decide +kernel
def t2027 : CertTree := (.dual 10001 [(59,p 0xb96b50b5a4bae49cc44f1c83162882),(353,p 0xb96b50b5a4bae49cc3cf1883162882),(117,p 0xb96b50b5a4baa49cc3cf1883122082),(59,p 0xb96b50b5a4ba639cc3cd1883122082),(530,p 0xb96b50b5a4aa639cc3cb14830e1882),(882,p 0xb96b50b5a499e39cc34910830e1882)] [])
theorem t2027_ok : checkTreeNode 12 85 6 [1,0,3,0,0,2,0,0,5,4,0] [] [] t2027 = true := by
  decide +kernel
def t2026 : CertTree := (.dual 8 [(1,p 0xb96b5172d282649cc44d1883122082),(2,p 0xb5ac1084)] [])
theorem t2026_ok : checkTreeNode 12 85 6 [1,0,3,0,0,2,0,5,0,4,0] [] [] t2026 = true := by
  decide +kernel
def t2025 : CertTree := (.dual 10002 [(357,p 0xb96b5175cb41c520c44f1c83162882),(429,p 0xb96b5175ca41c4a0c3cd1883122082),(71,p 0xb96b51754941c420c3c910830e1882),(357,p 0x5cb5a8ba2420e3c910830e1882),(715,p 0x172d6a26421034910830e1882)] [])
theorem t2025_ok : checkTreeNode 12 85 6 [1,0,3,0,0,2,5,0,0,4,0] [] [] t2025 = true := by
  decide +kernel
def t2024 : CertTree := (.dual 10004 [(738,p 0xb96b5175d528e612728f18831a3082),(205,p 0xb96b51754f1ce60e728910830e1882),(41,p 0x172d6a2ea9e39cc1ce50e1882),(205,p 0xb96b51544f1ce60e1882),(204,p 0xb96b51321080e1882),(41,p 0xb5ac4a52)] [])
theorem t2024_ok : checkTreeNode 12 85 6 [1,0,3,0,5,2,0,0,0,4,0] [] [] t2024 = true := by
  decide +kernel
def t2023 : CertTree := (.dual 10001 [(60,p 0xb96b5175d320e61e39481ca3162882),(181,p 0xb96b5175d320e61e39481ca3122082),(964,p 0xb96b5175d320e61e314814a3122082),(60,p 0xb96b51755320e61e314814a3122082),(181,p 0xb96b5174d120e61e314814a3122082),(120,p 0x5cb5a8ba288e730d14a4122082),(121,p 0x172d6a268a239cc14a50e1882)] [])
theorem t2023_ok : checkTreeNode 12 85 6 [1,0,3,5,0,2,0,0,0,4,0] [] [] t2023 = true := by
  decide +kernel
def t2022 : CertTree := (.dual 10000 [(81,p 0xb96b5175d528e62268c41842082102),(204,p 0xb96b5175d324e62268c41842082102),(81,p 0xb96b5175d324e62268a41842082102),(569,p 0xb96b5175d320e61e68a41842082102),(81,p 0x2e5ad45d74c83987922106),(244,p 0x2e5ad45533c73986922106),(1260,p 0x2e5ad44d13c73986922106),(244,p 0x2e5ad44c8420314a),(2439,p 0x5ad6)] [])
theorem t2022_ok : checkTreeNode 12 85 6 [1,5,3,0,0,2,0,0,0,4,0] [] [] t2022 = true := by
  decide +kernel
def t2021 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc44f1883162882),(1,p 0x172d6a2eba641cc3cd1483122082),(2,p 0x172d6a2eba241cc3cd1083122082),(3,p 0x5cb5a8ba288e730d14840e1882),(1,p 0x5cb5a888e738b10840a1082),(15,p 0x5ad6)] [])
theorem t2021_ok : checkTreeNode 12 85 6 [1,0,3,0,0,2,0,0,0,4,0] [5] [] t2021 = true := by
  decide +kernel
def t581 : CertTree := (.advance 5 7 t2053)
theorem t581_ok : checkTreeNode 12 85 5 [1,0,0,0,0,2,3,0,0,0,4] [] [] t581 = true := by
  dsimp only [t581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2053_ok]
  decide +kernel
def t580 : CertTree := (.dual 9998 [(312,p 0x172d6a2eb96838b4189a279e3882),(521,p 0x172d6a2ea92838941879e4922082),(417,p 0x172d6a2e990838841879248e1882),(208,p 0x2e5ad429291238a1082),(104,p 0xb96b50a4a438a1082),(209,p 0xb5ac38a1082),(208,p 0x2d6b0a1082),(4271,p 0x5ad6)] [])
theorem t580_ok : checkTreeNode 12 85 5 [1,0,0,0,0,2,3,0,0,4,0] [] [] t580 = true := by
  decide +kernel
def t579 : CertTree := (.dual 10002 [(56,p 0x175cb524b96838b418ba279e3882),(61,p 0x175cb524b96838b4189a279e3882),(57,p 0x175cb524b96838b41899e6922082),(843,p 0x175cb524a92838941879e4922082),(718,p 0xbae5a9244841c69638e1882),(162,p 0x5d729491238a1082),(415,p 0x5ca52818c6),(162,p 0x2e5294),(3317,p 0x5ad6)] [])
theorem t579_ok : checkTreeNode 12 85 5 [1,0,0,0,0,2,3,0,4,0,0] [] [] t579 = true := by
  decide +kernel
def t578 : CertTree := (.dual 10005 [(110,p 0x175d72d2816938b498aa689e3882),(74,p 0x175d72d2816938b498aa679e3882),(111,p 0x175d72d2816938b498aa279e3882),(92,p 0x175d72d2816938b49889e6922082),(129,p 0x175d72d2814938a49879e4922082),(792,p 0x175cb4a47924921882),(128,p 0x2eb94948b10840a1082),(332,p 0xbae525210840a1082),(129,p 0x2e5a9410840a1082),(3609,p 0x5ad6)] [])
theorem t578_ok : checkTreeNode 12 85 5 [1,0,0,0,0,2,3,4,0,0,0] [] [] t578 = true := by
  decide +kernel
def t577 : CertTree := (.dual 48 [(2,p 0x175d75cb41c4a0c21051e6962882),(1,p 0xbaebae4a0e21061a5922082),(2,p 0xbaebae420e21061a4922082),(3,p 0x5d75d121071638e1882),(1,p 0x5cb528421010840a1082),(15,p 0x5ad6)] [])
theorem t577_ok : checkTreeNode 12 85 5 [1,0,0,0,4,2,3,0,0,0,0] [] [] t577 = true := by
  decide +kernel
def t576 : CertTree := (.dual 10003 [(952,p 0x175d75ca41c420c3c72905922082),(477,p 0x175d74c941c420c3c72905922082),(1428,p 0x5ca5281084)] [])
theorem t576_ok : checkTreeNode 12 85 5 [1,0,0,4,0,2,3,0,0,0,0] [] [] t576 = true := by
  decide +kernel
def t575 : CertTree := (.dual 20 [(1,p 0x175d754941c4a0c3cf1883122082),(1,p 0x175d74c941c420c3cd1483122082),(2,p 0x175d74c841c420c3c910830e1882),(3,p 0x2e5294)] [])
theorem t575_ok : checkTreeNode 12 85 5 [1,0,4,0,0,2,3,0,0,0,0] [] [] t575 = true := by
  decide +kernel
def t574 : CertTree := (.conflictDup 0 2 5 7)
theorem t574_ok : checkTreeNode 12 85 5 [1,4,0,0,0,2,3,0,0,0,0] [] [] t574 = true := by
  decide +kernel
def t573 : CertTree := (.dual 48 [(2,p 0x2ebaeb96838941889e6962882),(1,p 0x2ebaeb92838841879a5922082),(2,p 0x2ebaeb90838841879a4922082),(3,p 0x175d744841c69638e1882),(1,p 0x172d4a10840b10840a1082),(15,p 0x5ad6)] [])
theorem t573_ok : checkTreeNode 12 85 5 [1,0,0,0,0,2,3,0,0,0,0] [4] [] t573 = true := by
  decide +kernel
def t563 : CertTree := (.branch false t2029 [(1,t2030),(3,t2031),(4,t2032),(6,t2033),(7,t2034),(8,t2035),(9,t2036)])
theorem t563_ok : checkTreeNode 12 85 5 [1,0,3,0,0,2,0,0,0,0,4] [] [] t563 = true := by
  dsimp only [t563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2029_ok,t2030_ok,t2031_ok,t2032_ok,t2033_ok,t2034_ok,t2035_ok,t2036_ok]
  decide +kernel
def t562 : CertTree := (.branch false t2021 [(1,t2022),(3,t2023),(4,t2024),(6,t2025),(7,t2026),(8,t2027),(10,t2028)])
theorem t562_ok : checkTreeNode 12 85 5 [1,0,3,0,0,2,0,0,0,4,0] [] [] t562 = true := by
  dsimp only [t562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2021_ok,t2022_ok,t2023_ok,t2024_ok,t2025_ok,t2026_ok,t2027_ok,t2028_ok]
  decide +kernel
def t561 : CertTree := (.dual 10003 [(385,p 0x175cb524bae59cc4cf1c831a3082),(384,p 0x175cb524ba641cc3cd1483122082),(962,p 0x175cb52499e39cc34910830e1882)] [])
theorem t561_ok : checkTreeNode 12 85 5 [1,0,3,0,0,2,0,0,4,0,0] [] [] t561 = true := by
  decide +kernel
def t560 : CertTree := (.dual 10001 [(769,p 0x175d72d282641cc44d1883122082),(385,p 0x175d72d282641cc3cd1483122082),(577,p 0x175d525282241cc34910830e1882),(192,p 0xbae4a5218a50e1882),(962,p 0x2e5294)] [])
theorem t560_ok : checkTreeNode 12 85 5 [1,0,3,0,0,2,0,4,0,0,0] [] [] t560 = true := by
  decide +kernel
def t559 : CertTree := (.dual 20 [(1,p 0x175d754941c4a0c3cf1883122082),(1,p 0x175d74c941c420c3cd1483122082),(2,p 0x175d74c841c420c3c910830e1882),(3,p 0x2e5294)] [])
theorem t559_ok : checkTreeNode 12 85 5 [1,0,3,0,0,2,4,0,0,0,0] [] [] t559 = true := by
  decide +kernel
def t558 : CertTree := (.dual 10000 [(550,p 0x175d75d728e612728f1c831a3082),(207,p 0x175d75d320e610728d1883162882),(137,p 0x2ebae99e39cc10840e1882),(92,p 0xbaeaa639ce10840e1882),(253,p 0x5d75531ce70e1882),(137,p 0x5d75511ce70e1882),(92,p 0x5d74d11ce70e1882)] [])
theorem t558_ok : checkTreeNode 12 85 5 [1,0,3,0,4,2,0,0,0,0,0] [] [] t558 = true := by
  decide +kernel
def t557 : CertTree := (.dual 10003 [(1429,p 0x175d75d320e61e394814a3122082),(1428,p 0x5ca5281084)] [])
theorem t557_ok : checkTreeNode 12 85 5 [1,0,3,4,0,2,0,0,0,0,0] [] [] t557 = true := by
  decide +kernel
def t556 : CertTree := (.dual 10000 [(81,p 0x175d75d528e62268c41842082102),(204,p 0x175d75d324e62268c41842082102),(81,p 0x175d75d324e62268a41842082102),(569,p 0x175d75d320e61e68a41842082102),(81,p 0x5d75d74c83987922106),(244,p 0x5d75533c73986922106),(1260,p 0x5d74d13c73986922106),(244,p 0x5d74c8420314a),(2439,p 0x5ad6)] [])
theorem t556_ok : checkTreeNode 12 85 5 [1,4,3,0,0,2,0,0,0,0,0] [] [] t556 = true := by
  decide +kernel
def t555 : CertTree := (.dual 48 [(2,p 0x2ebaebae49cc44f1883162882),(1,p 0x2ebaeba641cc3cd1483122082),(2,p 0x2ebaeba241cc3cd1083122082),(3,p 0xbaeba288e730d14840e1882),(1,p 0x5cb52888e738b10840a1082),(15,p 0x5ad6)] [])
theorem t555_ok : checkTreeNode 12 85 5 [1,0,3,0,0,2,0,0,0,0,0] [4] [] t555 = true := by
  decide +kernel
def t105 : CertTree := (.branch false t573 [(1,t574),(2,t575),(3,t576),(4,t577),(7,t578),(8,t579),(9,t580),(10,t581)])
theorem t105_ok : checkTreeNode 12 85 4 [1,0,0,0,0,2,3,0,0,0,0] [] [] t105 = true := by
  dsimp only [t105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t573_ok,t574_ok,t575_ok,t576_ok,t577_ok,t578_ok,t579_ok,t580_ok,t581_ok]
  decide +kernel
def t104 : CertTree := (.dual 9998 [(294,p 0x2ebaebae51cc28e52279a3082),(294,p 0x2ebaebaa49cc24e51e69a3082),(294,p 0x2ebae9a239cc1ce51a38e1882),(294,p 0x2ebae99e39cc1ce51a38e1882),(883,p 0x5d74c842038a1082),(882,p 0x2e5294)] [])
theorem t104_ok : checkTreeNode 12 85 4 [1,0,0,0,3,2,0,0,0,0,0] [] [] t104 = true := by
  decide +kernel
def t102 : CertTree := (.branch false t555 [(1,t556),(3,t557),(4,t558),(6,t559),(7,t560),(8,t561),(9,t562),(10,t563)])
theorem t102_ok : checkTreeNode 12 85 4 [1,0,3,0,0,2,0,0,0,0,0] [] [] t102 = true := by
  dsimp only [t102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t555_ok,t556_ok,t557_ok,t558_ok,t559_ok,t560_ok,t561_ok,t562_ok,t563_ok]
  decide +kernel
end Pure12L85
