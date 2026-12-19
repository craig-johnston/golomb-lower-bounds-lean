import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210396 : CertTree := (.conflictDup 4 6 8 11)
theorem t210396_ok : checkTreeNode 12 85 17 [1,8,4,10,15,6,11,7,16,2,3] [] [] t210396 = true := by
  decide +kernel
def t210395 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210395_ok : checkTreeNode 12 85 17 [1,8,4,10,15,6,11,7,0,2,3] [16] [] t210395 = true := by
  decide +kernel
def t208832 : CertTree := (.conflictDup 5 7 8 10)
theorem t208832_ok : checkTreeNode 12 85 16 [1,9,4,8,0,6,11,7,15,2,3] [] [] t208832 = true := by
  decide +kernel
def t208831 : CertTree := (.conflictDup 1 4 4 6)
theorem t208831_ok : checkTreeNode 12 85 16 [1,9,4,8,15,6,11,7,0,2,3] [] [] t208831 = true := by
  decide +kernel
def t208830 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t208830_ok : checkTreeNode 12 85 16 [1,9,4,8,0,6,11,7,0,2,3] [15] [] t208830 = true := by
  decide +kernel
def t208829 : CertTree := (.conflictDup 5 7 8 10)
theorem t208829_ok : checkTreeNode 12 85 16 [1,8,4,10,0,6,11,7,15,2,3] [] [] t208829 = true := by
  decide +kernel
def t208828 : CertTree := (.branch false t210395 [(8,t210396)])
theorem t208828_ok : checkTreeNode 12 85 16 [1,8,4,10,15,6,11,7,0,2,3] [] [] t208828 = true := by
  dsimp only [t208828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210395_ok,t210396_ok]
  decide +kernel
def t208827 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t208827_ok : checkTreeNode 12 85 16 [1,8,4,10,0,6,11,7,0,2,3] [15] [] t208827 = true := by
  decide +kernel
def t203510 : CertTree := (.branch false t208830 [(4,t208831),(8,t208832)])
theorem t203510_ok : checkTreeNode 12 85 15 [1,9,4,8,0,6,11,7,0,2,3] [] [] t203510 = true := by
  dsimp only [t203510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208830_ok,t208831_ok,t208832_ok]
  decide +kernel
def t203509 : CertTree := (.conflictDup 4 6 8 10)
theorem t203509_ok : checkTreeNode 12 85 15 [1,8,4,0,10,6,11,7,14,2,3] [] [] t203509 = true := by
  decide +kernel
def t203508 : CertTree := (.conflictDup 2 4 6 8)
theorem t203508_ok : checkTreeNode 12 85 15 [1,8,4,14,10,6,11,7,0,2,3] [] [] t203508 = true := by
  decide +kernel
def t203507 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203507_ok : checkTreeNode 12 85 15 [1,8,4,0,10,6,11,7,0,2,3] [14] [] t203507 = true := by
  decide +kernel
def t203506 : CertTree := (.conflictDup 4 6 8 10)
theorem t203506_ok : checkTreeNode 12 85 15 [1,8,4,11,10,6,0,7,14,2,3] [] [] t203506 = true := by
  decide +kernel
def t203505 : CertTree := (.conflictDup 3 5 6 8)
theorem t203505_ok : checkTreeNode 12 85 15 [1,8,4,11,10,6,14,7,0,2,3] [] [] t203505 = true := by
  decide +kernel
def t203504 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t203504_ok : checkTreeNode 12 85 15 [1,8,4,11,10,6,0,7,0,2,3] [14] [] t203504 = true := by
  decide +kernel
def t203503 : CertTree := (.branch false t208827 [(4,t208828),(8,t208829)])
theorem t203503_ok : checkTreeNode 12 85 15 [1,8,4,10,0,6,11,7,0,2,3] [] [] t203503 = true := by
  dsimp only [t203503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208827_ok,t208828_ok,t208829_ok]
  decide +kernel
def t203502 : CertTree := (.conflictDup 5 7 8 11)
theorem t203502_ok : checkTreeNode 12 85 15 [1,7,4,0,10,6,13,9,14,2,3] [] [] t203502 = true := by
  decide +kernel
def t203501 : CertTree := (.conflictDup 2 5 5 8)
theorem t203501_ok : checkTreeNode 12 85 15 [1,7,4,14,10,6,13,9,0,2,3] [] [] t203501 = true := by
  decide +kernel
def t203500 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203500_ok : checkTreeNode 12 85 15 [1,7,4,0,10,6,13,9,0,2,3] [14] [] t203500 = true := by
  decide +kernel
def t190998 : CertTree := (.conflictDup 2 5 7 11)
theorem t190998_ok : checkTreeNode 12 85 14 [1,0,4,11,10,6,8,13,7,2,3] [] [] t190998 = true := by
  decide +kernel
def t190997 : CertTree := (.conflictDup 0 2 5 7)
theorem t190997_ok : checkTreeNode 12 85 14 [1,13,4,11,10,6,8,0,7,2,3] [] [] t190997 = true := by
  decide +kernel
def t190996 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t190996_ok : checkTreeNode 12 85 14 [1,0,4,11,10,6,8,0,7,2,3] [13] [] t190996 = true := by
  decide +kernel
def t190995 : CertTree := (.conflictDup 3 6 7 11)
theorem t190995_ok : checkTreeNode 12 85 14 [1,0,4,11,8,6,10,13,7,2,3] [] [] t190995 = true := by
  decide +kernel
def t190994 : CertTree := (.conflictDup 0 2 4 6)
theorem t190994_ok : checkTreeNode 12 85 14 [1,13,4,11,8,6,10,0,7,2,3] [] [] t190994 = true := by
  decide +kernel
def t190993 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t190993_ok : checkTreeNode 12 85 14 [1,0,4,11,8,6,10,0,7,2,3] [13] [] t190993 = true := by
  decide +kernel
def t190992 : CertTree := (.advance 0 3 t203510)
theorem t190992_ok : checkTreeNode 12 85 14 [1,9,4,8,0,6,11,7,0,2,3] [] [] t190992 = true := by
  dsimp only [t190992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203510_ok]
  decide +kernel
def t190991 : CertTree := (.branch false t203507 [(3,t203508),(8,t203509)])
theorem t190991_ok : checkTreeNode 12 85 14 [1,8,4,0,10,6,11,7,0,2,3] [] [] t190991 = true := by
  dsimp only [t190991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203507_ok,t203508_ok,t203509_ok]
  decide +kernel
def t190990 : CertTree := (.branch false t203504 [(6,t203505),(8,t203506)])
theorem t190990_ok : checkTreeNode 12 85 14 [1,8,4,11,10,6,0,7,0,2,3] [] [] t190990 = true := by
  dsimp only [t190990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203504_ok,t203505_ok,t203506_ok]
  decide +kernel
def t190989 : CertTree := (.advance 2 4 t203503)
theorem t190989_ok : checkTreeNode 12 85 14 [1,8,4,10,0,6,11,7,0,2,3] [] [] t190989 = true := by
  dsimp only [t190989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203503_ok]
  decide +kernel
def t190988 : CertTree := (.dual 2 [(1,p 0xf1ce6122106)] [])
theorem t190988_ok : checkTreeNode 12 85 14 [1,7,4,0,10,6,0,9,13,2,3] [] [] t190988 = true := by
  decide +kernel
def t190987 : CertTree := (.branch false t203500 [(3,t203501),(8,t203502)])
theorem t190987_ok : checkTreeNode 12 85 14 [1,7,4,0,10,6,13,9,0,2,3] [] [] t190987 = true := by
  dsimp only [t190987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203500_ok,t203501_ok,t203502_ok]
  decide +kernel
def t190986 : CertTree := (.dual 2 [(1,p 0xa4a439ce)] [])
theorem t190986_ok : checkTreeNode 12 85 14 [1,7,4,13,10,6,0,9,0,2,3] [] [] t190986 = true := by
  decide +kernel
def t190985 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t190985_ok : checkTreeNode 12 85 14 [1,7,4,0,10,6,0,9,0,2,3] [13] [] t190985 = true := by
  decide +kernel
def t166071 : CertTree := (.branch false t190996 [(1,t190997),(7,t190998)])
theorem t166071_ok : checkTreeNode 12 85 13 [1,0,4,11,10,6,8,0,7,2,3] [] [] t166071 = true := by
  dsimp only [t166071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190996_ok,t190997_ok,t190998_ok]
  decide +kernel
def t166070 : CertTree := (.branch false t190993 [(1,t190994),(7,t190995)])
theorem t166070_ok : checkTreeNode 12 85 13 [1,0,4,11,8,6,10,0,7,2,3] [] [] t166070 = true := by
  dsimp only [t166070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190993_ok,t190994_ok,t190995_ok]
  decide +kernel
def t166069 : CertTree := (.advance 1 3 t190992)
theorem t166069_ok : checkTreeNode 12 85 13 [1,9,4,8,0,6,11,7,0,2,3] [] [] t166069 = true := by
  dsimp only [t166069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190992_ok]
  decide +kernel
def t166068 : CertTree := (.advance 0 3 t190991)
theorem t166068_ok : checkTreeNode 12 85 13 [1,8,4,0,10,6,11,7,0,2,3] [] [] t166068 = true := by
  dsimp only [t166068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190991_ok]
  decide +kernel
def t166067 : CertTree := (.advance 0 3 t190990)
theorem t166067_ok : checkTreeNode 12 85 13 [1,8,4,11,10,6,0,7,0,2,3] [] [] t166067 = true := by
  dsimp only [t166067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190990_ok]
  decide +kernel
def t166066 : CertTree := (.advance 0 3 t190989)
theorem t166066_ok : checkTreeNode 12 85 13 [1,8,4,10,0,6,11,7,0,2,3] [] [] t166066 = true := by
  dsimp only [t166066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190989_ok]
  decide +kernel
def t166065 : CertTree := (.dual 10000 [(60,p 0x1e39481ca3162882),(181,p 0x1e39481ca3122082),(1205,p 0x1e314814a3122082),(120,p 0xd14a4122082),(121,p 0x14a50e1882)] [])
theorem t166065_ok : checkTreeNode 12 85 13 [1,0,4,7,0,6,9,12,8,2,3] [] [] t166065 = true := by
  decide +kernel
def t166064 : CertTree := (.dual 6 [(1,p 0x2e420e2106122082)] [])
theorem t166064_ok : checkTreeNode 12 85 13 [1,0,4,7,12,6,9,0,8,2,3] [] [] t166064 = true := by
  decide +kernel
def t166063 : CertTree := (.conflictDup 0 2 8 11)
theorem t166063_ok : checkTreeNode 12 85 13 [1,12,4,7,0,6,9,0,8,2,3] [] [] t166063 = true := by
  decide +kernel
def t166062 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t166062_ok : checkTreeNode 12 85 13 [1,0,4,7,0,6,9,0,8,2,3] [12] [] t166062 = true := by
  decide +kernel
def t166061 : CertTree := (.branch false t190985 [(3,t190986),(6,t190987),(8,t190988)])
theorem t166061_ok : checkTreeNode 12 85 13 [1,7,4,0,10,6,0,9,0,2,3] [] [] t166061 = true := by
  dsimp only [t166061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190985_ok,t190986_ok,t190987_ok,t190988_ok]
  decide +kernel
def t129994 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t129994_ok : checkTreeNode 12 85 12 [1,0,4,0,10,6,8,11,7,2,3] [] [] t129994 = true := by
  decide +kernel
def t129993 : CertTree := (.advance 8 11 t166071)
theorem t129993_ok : checkTreeNode 12 85 12 [1,0,4,11,10,6,8,0,7,2,3] [] [] t129993 = true := by
  dsimp only [t129993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166071_ok]
  decide +kernel
def t129992 : CertTree := (.conflictDup 0 2 8 11)
theorem t129992_ok : checkTreeNode 12 85 12 [1,11,4,0,10,6,8,0,7,2,3] [] [] t129992 = true := by
  decide +kernel
def t129991 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t129991_ok : checkTreeNode 12 85 12 [1,0,4,0,10,6,8,0,7,2,3] [11] [] t129991 = true := by
  decide +kernel
def t129990 : CertTree := (.dual 10000 [(117,p 0xf1c83162882),(547,p 0xf1883162882),(78,p 0xb1483122082),(1055,p 0x910830e1882)] [])
theorem t129990_ok : checkTreeNode 12 85 12 [1,0,4,0,8,6,10,11,7,2,3] [] [] t129990 = true := by
  decide +kernel
def t129989 : CertTree := (.advance 8 11 t166070)
theorem t129989_ok : checkTreeNode 12 85 12 [1,0,4,11,8,6,10,0,7,2,3] [] [] t129989 = true := by
  dsimp only [t129989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166070_ok]
  decide +kernel
def t129988 : CertTree := (.conflictDup 0 2 8 11)
theorem t129988_ok : checkTreeNode 12 85 12 [1,11,4,0,8,6,10,0,7,2,3] [] [] t129988 = true := by
  decide +kernel
def t129987 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t129987_ok : checkTreeNode 12 85 12 [1,0,4,0,8,6,10,0,7,2,3] [11] [] t129987 = true := by
  decide +kernel
def t129986 : CertTree := (.conflictDup 1 3 8 10)
theorem t129986_ok : checkTreeNode 12 85 12 [1,9,4,8,0,6,0,7,11,2,3] [] [] t129986 = true := by
  decide +kernel
def t129985 : CertTree := (.advance 2 4 t166069)
theorem t129985_ok : checkTreeNode 12 85 12 [1,9,4,8,0,6,11,7,0,2,3] [] [] t129985 = true := by
  dsimp only [t129985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166069_ok]
  decide +kernel
def t129984 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc),(3333,p 0x39ce)] [])
theorem t129984_ok : checkTreeNode 12 85 12 [1,9,4,8,11,6,0,7,0,2,3] [] [] t129984 = true := by
  decide +kernel
def t129983 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129983_ok : checkTreeNode 12 85 12 [1,9,4,8,0,6,0,7,0,2,3] [11] [] t129983 = true := by
  decide +kernel
def t129982 : CertTree := (.conflictDup 5 7 8 11)
theorem t129982_ok : checkTreeNode 12 85 12 [1,8,4,0,0,6,10,7,11,2,3] [] [] t129982 = true := by
  decide +kernel
def t129981 : CertTree := (.conflictDup 4 6 6 8)
theorem t129981_ok : checkTreeNode 12 85 12 [1,8,4,0,11,6,10,7,0,2,3] [] [] t129981 = true := by
  decide +kernel
def t129980 : CertTree := (.conflictDup 1 4 5 8)
theorem t129980_ok : checkTreeNode 12 85 12 [1,8,4,11,0,6,10,7,0,2,3] [] [] t129980 = true := by
  decide +kernel
def t129979 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t129979_ok : checkTreeNode 12 85 12 [1,8,4,0,0,6,10,7,0,2,3] [11] [] t129979 = true := by
  decide +kernel
def t129978 : CertTree := (.conflictDup 4 6 8 11)
theorem t129978_ok : checkTreeNode 12 85 12 [1,8,4,0,10,6,0,7,11,2,3] [] [] t129978 = true := by
  decide +kernel
def t129977 : CertTree := (.advance 1 3 t166068)
theorem t129977_ok : checkTreeNode 12 85 12 [1,8,4,0,10,6,11,7,0,2,3] [] [] t129977 = true := by
  dsimp only [t129977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166068_ok]
  decide +kernel
def t129976 : CertTree := (.advance 1 3 t166067)
theorem t129976_ok : checkTreeNode 12 85 12 [1,8,4,11,10,6,0,7,0,2,3] [] [] t129976 = true := by
  dsimp only [t129976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166067_ok]
  decide +kernel
def t129975 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129975_ok : checkTreeNode 12 85 12 [1,8,4,0,10,6,0,7,0,2,3] [11] [] t129975 = true := by
  decide +kernel
def t129974 : CertTree := (.conflictDup 0 3 8 10)
theorem t129974_ok : checkTreeNode 12 85 12 [1,8,4,10,0,6,0,7,11,2,3] [] [] t129974 = true := by
  decide +kernel
def t129973 : CertTree := (.advance 1 3 t166066)
theorem t129973_ok : checkTreeNode 12 85 12 [1,8,4,10,0,6,11,7,0,2,3] [] [] t129973 = true := by
  dsimp only [t129973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166066_ok]
  decide +kernel
def t129972 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc),(3333,p 0x39ce)] [])
theorem t129972_ok : checkTreeNode 12 85 12 [1,8,4,10,11,6,0,7,0,2,3] [] [] t129972 = true := by
  decide +kernel
def t129971 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129971_ok : checkTreeNode 12 85 12 [1,8,4,10,0,6,0,7,0,2,3] [11] [] t129971 = true := by
  decide +kernel
def t129970 : CertTree := (.branch false t166062 [(1,t166063),(4,t166064),(7,t166065)])
theorem t129970_ok : checkTreeNode 12 85 12 [1,0,4,7,0,6,9,0,8,2,3] [] [] t129970 = true := by
  dsimp only [t129970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166062_ok,t166063_ok,t166064_ok,t166065_ok]
  decide +kernel
def t129969 : CertTree := (.advance 0 3 t166061)
theorem t129969_ok : checkTreeNode 12 85 12 [1,7,4,0,10,6,0,9,0,2,3] [] [] t129969 = true := by
  dsimp only [t129969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166061_ok]
  decide +kernel
def t92313 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t92313_ok : checkTreeNode 12 85 11 [1,0,4,0,0,6,8,10,7,2,3] [] [] t92313 = true := by
  decide +kernel
def t92312 : CertTree := (.branch false t129991 [(1,t129992),(3,t129993),(7,t129994)])
theorem t92312_ok : checkTreeNode 12 85 11 [1,0,4,0,10,6,8,0,7,2,3] [] [] t92312 = true := by
  dsimp only [t92312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129991_ok,t129992_ok,t129993_ok,t129994_ok]
  decide +kernel
def t92311 : CertTree := (.conflictDup 2 4 5 7)
theorem t92311_ok : checkTreeNode 12 85 11 [1,0,4,10,0,6,8,0,7,2,3] [] [] t92311 = true := by
  decide +kernel
def t92310 : CertTree := (.conflictDup 1 3 5 7)
theorem t92310_ok : checkTreeNode 12 85 11 [1,10,4,0,0,6,8,0,7,2,3] [] [] t92310 = true := by
  decide +kernel
def t92309 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t92309_ok : checkTreeNode 12 85 11 [1,0,4,0,0,6,8,0,7,2,3] [10] [] t92309 = true := by
  decide +kernel
def t92308 : CertTree := (.dual 10001 [(313,p 0x1520e60e728d14830e1882),(937,p 0x111ce60e728d14830e1882),(312,p 0x111ce60e728b10830e1882),(938,p 0x88e730b10830e1882)] [])
theorem t92308_ok : checkTreeNode 12 85 11 [1,0,4,0,8,6,0,10,7,2,3] [] [] t92308 = true := by
  decide +kernel
def t92307 : CertTree := (.branch false t129987 [(1,t129988),(3,t129989),(7,t129990)])
theorem t92307_ok : checkTreeNode 12 85 11 [1,0,4,0,8,6,10,0,7,2,3] [] [] t92307 = true := by
  dsimp only [t92307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129987_ok,t129988_ok,t129989_ok,t129990_ok]
  decide +kernel
def t92306 : CertTree := (.conflictDup 2 4 4 6)
theorem t92306_ok : checkTreeNode 12 85 11 [1,0,4,10,8,6,0,0,7,2,3] [] [] t92306 = true := by
  decide +kernel
def t92305 : CertTree := (.conflictDup 1 3 4 6)
theorem t92305_ok : checkTreeNode 12 85 11 [1,10,4,0,8,6,0,0,7,2,3] [] [] t92305 = true := by
  decide +kernel
def t92304 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t92304_ok : checkTreeNode 12 85 11 [1,0,4,0,8,6,0,0,7,2,3] [10] [] t92304 = true := by
  decide +kernel
def t92303 : CertTree := (.conflictDup 6 8 8 11)
theorem t92303_ok : checkTreeNode 12 85 11 [1,0,4,9,0,6,8,7,10,2,3] [] [] t92303 = true := by
  decide +kernel
def t92302 : CertTree := (.dual 6 [(1,p 0x172d28122082)] [])
theorem t92302_ok : checkTreeNode 12 85 11 [1,0,4,9,10,6,8,7,0,2,3] [] [] t92302 = true := by
  decide +kernel
def t92301 : CertTree := (.conflictDup 0 3 6 8)
theorem t92301_ok : checkTreeNode 12 85 11 [1,10,4,9,0,6,8,7,0,2,3] [] [] t92301 = true := by
  decide +kernel
def t92300 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92300_ok : checkTreeNode 12 85 11 [1,0,4,9,0,6,8,7,0,2,3] [10] [] t92300 = true := by
  decide +kernel
def t92299 : CertTree := (.conflictDup 5 7 8 11)
theorem t92299_ok : checkTreeNode 12 85 11 [1,0,4,0,8,6,9,7,10,2,3] [] [] t92299 = true := by
  decide +kernel
def t92298 : CertTree := (.conflictDup 2 5 5 8)
theorem t92298_ok : checkTreeNode 12 85 11 [1,0,4,10,8,6,9,7,0,2,3] [] [] t92298 = true := by
  decide +kernel
def t92297 : CertTree := (.conflictDup 0 3 5 7)
theorem t92297_ok : checkTreeNode 12 85 11 [1,10,4,0,8,6,9,7,0,2,3] [] [] t92297 = true := by
  decide +kernel
def t92296 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92296_ok : checkTreeNode 12 85 11 [1,0,4,0,8,6,9,7,0,2,3] [10] [] t92296 = true := by
  decide +kernel
def t92295 : CertTree := (.conflictDup 5 7 8 11)
theorem t92295_ok : checkTreeNode 12 85 11 [1,0,4,8,0,6,9,7,10,2,3] [] [] t92295 = true := by
  decide +kernel
def t92294 : CertTree := (.conflictDup 4 6 6 8)
theorem t92294_ok : checkTreeNode 12 85 11 [1,0,4,8,10,6,9,7,0,2,3] [] [] t92294 = true := by
  decide +kernel
def t92293 : CertTree := (.conflictDup 1 4 5 8)
theorem t92293_ok : checkTreeNode 12 85 11 [1,10,4,8,0,6,9,7,0,2,3] [] [] t92293 = true := by
  decide +kernel
def t92292 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92292_ok : checkTreeNode 12 85 11 [1,0,4,8,0,6,9,7,0,2,3] [10] [] t92292 = true := by
  decide +kernel
def t92291 : CertTree := (.branch false t129983 [(4,t129984),(6,t129985),(8,t129986)])
theorem t92291_ok : checkTreeNode 12 85 11 [1,9,4,8,0,6,0,7,0,2,3] [] [] t92291 = true := by
  dsimp only [t92291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129983_ok,t129984_ok,t129985_ok,t129986_ok]
  decide +kernel
def t92290 : CertTree := (.conflictDup 1 3 8 10)
theorem t92290_ok : checkTreeNode 12 85 11 [1,8,4,0,0,6,0,7,10,2,3] [] [] t92290 = true := by
  decide +kernel
def t92289 : CertTree := (.branch false t129979 [(3,t129980),(4,t129981),(8,t129982)])
theorem t92289_ok : checkTreeNode 12 85 11 [1,8,4,0,0,6,10,7,0,2,3] [] [] t92289 = true := by
  dsimp only [t92289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129979_ok,t129980_ok,t129981_ok,t129982_ok]
  decide +kernel
def t92288 : CertTree := (.branch false t129975 [(3,t129976),(6,t129977),(8,t129978)])
theorem t92288_ok : checkTreeNode 12 85 11 [1,8,4,0,10,6,0,7,0,2,3] [] [] t92288 = true := by
  dsimp only [t92288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129975_ok,t129976_ok,t129977_ok,t129978_ok]
  decide +kernel
def t92287 : CertTree := (.branch false t129971 [(4,t129972),(6,t129973),(8,t129974)])
theorem t92287_ok : checkTreeNode 12 85 11 [1,8,4,10,0,6,0,7,0,2,3] [] [] t92287 = true := by
  dsimp only [t92287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129971_ok,t129972_ok,t129973_ok,t129974_ok]
  decide +kernel
def t92286 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t92286_ok : checkTreeNode 12 85 11 [1,8,4,0,0,6,0,7,0,2,3] [10] [] t92286 = true := by
  decide +kernel
def t92285 : CertTree := (.conflictDup 4 7 7 10)
theorem t92285_ok : checkTreeNode 12 85 11 [1,0,4,0,8,6,7,9,10,2,3] [] [] t92285 = true := by
  decide +kernel
def t92284 : CertTree := (.conflictDup 2 5 5 8)
theorem t92284_ok : checkTreeNode 12 85 11 [1,0,4,10,8,6,7,9,0,2,3] [] [] t92284 = true := by
  decide +kernel
def t92283 : CertTree := (.conflictDup 1 3 4 6)
theorem t92283_ok : checkTreeNode 12 85 11 [1,10,4,0,8,6,7,9,0,2,3] [] [] t92283 = true := by
  decide +kernel
def t92282 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92282_ok : checkTreeNode 12 85 11 [1,0,4,0,8,6,7,9,0,2,3] [10] [] t92282 = true := by
  decide +kernel
def t92281 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92281_ok : checkTreeNode 12 85 11 [1,0,4,8,0,6,7,10,9,2,3] [] [] t92281 = true := by
  decide +kernel
def t92280 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t92280_ok : checkTreeNode 12 85 11 [1,0,4,8,10,6,7,0,9,2,3] [] [] t92280 = true := by
  decide +kernel
def t92279 : CertTree := (.conflictDup 1 3 8 11)
theorem t92279_ok : checkTreeNode 12 85 11 [1,10,4,8,0,6,7,0,9,2,3] [] [] t92279 = true := by
  decide +kernel
def t92278 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t92278_ok : checkTreeNode 12 85 11 [1,0,4,8,0,6,7,0,9,2,3] [10] [] t92278 = true := by
  decide +kernel
def t92277 : CertTree := (.conflictDup 2 4 8 10)
theorem t92277_ok : checkTreeNode 12 85 11 [1,0,4,8,0,6,7,9,10,2,3] [] [] t92277 = true := by
  decide +kernel
def t92276 : CertTree := (.conflictDup 4 6 6 8)
theorem t92276_ok : checkTreeNode 12 85 11 [1,0,4,8,10,6,7,9,0,2,3] [] [] t92276 = true := by
  decide +kernel
def t92275 : CertTree := (.conflictDup 1 4 5 8)
theorem t92275_ok : checkTreeNode 12 85 11 [1,10,4,8,0,6,7,9,0,2,3] [] [] t92275 = true := by
  decide +kernel
def t92274 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92274_ok : checkTreeNode 12 85 11 [1,0,4,8,0,6,7,9,0,2,3] [10] [] t92274 = true := by
  decide +kernel
def t92273 : CertTree := (.conflictDup 5 7 8 11)
theorem t92273_ok : checkTreeNode 12 85 11 [1,0,4,0,7,6,9,8,10,2,3] [] [] t92273 = true := by
  decide +kernel
def t92272 : CertTree := (.conflictDup 3 5 6 8)
theorem t92272_ok : checkTreeNode 12 85 11 [1,0,4,10,7,6,9,8,0,2,3] [] [] t92272 = true := by
  decide +kernel
def t92271 : CertTree := (.conflictDup 0 3 5 7)
theorem t92271_ok : checkTreeNode 12 85 11 [1,10,4,0,7,6,9,8,0,2,3] [] [] t92271 = true := by
  decide +kernel
def t92270 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92270_ok : checkTreeNode 12 85 11 [1,0,4,0,7,6,9,8,0,2,3] [10] [] t92270 = true := by
  decide +kernel
def t92269 : CertTree := (.conflictDup 4 7 7 10)
theorem t92269_ok : checkTreeNode 12 85 11 [1,0,4,0,7,6,8,9,10,2,3] [] [] t92269 = true := by
  decide +kernel
def t92268 : CertTree := (.conflictDup 3 5 6 8)
theorem t92268_ok : checkTreeNode 12 85 11 [1,0,4,10,7,6,8,9,0,2,3] [] [] t92268 = true := by
  decide +kernel
def t92267 : CertTree := (.conflictDup 1 3 5 7)
theorem t92267_ok : checkTreeNode 12 85 11 [1,10,4,0,7,6,8,9,0,2,3] [] [] t92267 = true := by
  decide +kernel
def t92266 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92266_ok : checkTreeNode 12 85 11 [1,0,4,0,7,6,8,9,0,2,3] [10] [] t92266 = true := by
  decide +kernel
def t92265 : CertTree := (.advance 2 4 t129970)
theorem t92265_ok : checkTreeNode 12 85 11 [1,0,4,7,0,6,9,0,8,2,3] [] [] t92265 = true := by
  dsimp only [t92265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129970_ok]
  decide +kernel
def t92264 : CertTree := (.conflictDup 5 7 8 11)
theorem t92264_ok : checkTreeNode 12 85 11 [1,0,4,7,0,6,9,8,10,2,3] [] [] t92264 = true := by
  decide +kernel
def t92263 : CertTree := (.conflictDup 3 5 6 8)
theorem t92263_ok : checkTreeNode 12 85 11 [1,0,4,7,10,6,9,8,0,2,3] [] [] t92263 = true := by
  decide +kernel
def t92262 : CertTree := (.conflictDup 0 3 5 7)
theorem t92262_ok : checkTreeNode 12 85 11 [1,10,4,7,0,6,9,8,0,2,3] [] [] t92262 = true := by
  decide +kernel
def t92261 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92261_ok : checkTreeNode 12 85 11 [1,0,4,7,0,6,9,8,0,2,3] [10] [] t92261 = true := by
  decide +kernel
def t92260 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92260_ok : checkTreeNode 12 85 11 [1,0,4,7,0,6,8,9,10,2,3] [] [] t92260 = true := by
  decide +kernel
def t92259 : CertTree := (.conflictDup 3 5 6 8)
theorem t92259_ok : checkTreeNode 12 85 11 [1,0,4,7,10,6,8,9,0,2,3] [] [] t92259 = true := by
  decide +kernel
def t92258 : CertTree := (.conflictDup 1 3 5 7)
theorem t92258_ok : checkTreeNode 12 85 11 [1,10,4,7,0,6,8,9,0,2,3] [] [] t92258 = true := by
  decide +kernel
def t92257 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92257_ok : checkTreeNode 12 85 11 [1,0,4,7,0,6,8,9,0,2,3] [10] [] t92257 = true := by
  decide +kernel
def t92256 : CertTree := (.conflictDup 0 3 8 10)
theorem t92256_ok : checkTreeNode 12 85 11 [1,7,4,0,0,6,0,9,10,2,3] [] [] t92256 = true := by
  decide +kernel
def t92255 : CertTree := (.dual 10000 [(3333,p 0xb4a46922106),(3334,p 0x162108)] [])
theorem t92255_ok : checkTreeNode 12 85 11 [1,7,4,0,0,6,10,9,0,2,3] [] [] t92255 = true := by
  decide +kernel
def t92254 : CertTree := (.advance 1 3 t129969)
theorem t92254_ok : checkTreeNode 12 85 11 [1,7,4,0,10,6,0,9,0,2,3] [] [] t92254 = true := by
  dsimp only [t92254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129969_ok]
  decide +kernel
def t92253 : CertTree := (.dual 5 [(1,p 0xb9494111ce61a2948),(2,p 0x739c294a)] [])
theorem t92253_ok : checkTreeNode 12 85 11 [1,7,4,10,0,6,0,9,0,2,3] [] [] t92253 = true := by
  decide +kernel
def t92252 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t92252_ok : checkTreeNode 12 85 11 [1,7,4,0,0,6,0,9,0,2,3] [10] [] t92252 = true := by
  decide +kernel
def t55837 : CertTree := (.branch false t92309 [(1,t92310),(3,t92311),(4,t92312),(7,t92313)])
theorem t55837_ok : checkTreeNode 12 85 10 [1,0,4,0,0,6,8,0,7,2,3] [] [] t55837 = true := by
  dsimp only [t55837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92309_ok,t92310_ok,t92311_ok,t92312_ok,t92313_ok]
  decide +kernel
def t55836 : CertTree := (.branch false t92304 [(1,t92305),(3,t92306),(6,t92307),(7,t92308)])
theorem t55836_ok : checkTreeNode 12 85 10 [1,0,4,0,8,6,0,0,7,2,3] [] [] t55836 = true := by
  dsimp only [t55836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92304_ok,t92305_ok,t92306_ok,t92307_ok,t92308_ok]
  decide +kernel
def t55835 : CertTree := (.conflictDup 5 7 8 11)
theorem t55835_ok : checkTreeNode 12 85 10 [1,0,4,0,0,6,8,7,9,2,3] [] [] t55835 = true := by
  decide +kernel
def t55834 : CertTree := (.conflictDup 4 6 6 8)
theorem t55834_ok : checkTreeNode 12 85 10 [1,0,4,0,9,6,8,7,0,2,3] [] [] t55834 = true := by
  decide +kernel
def t55833 : CertTree := (.branch false t92300 [(1,t92301),(4,t92302),(8,t92303)])
theorem t55833_ok : checkTreeNode 12 85 10 [1,0,4,9,0,6,8,7,0,2,3] [] [] t55833 = true := by
  dsimp only [t55833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92300_ok,t92301_ok,t92302_ok,t92303_ok]
  decide +kernel
def t55832 : CertTree := (.conflictDup 0 3 5 7)
theorem t55832_ok : checkTreeNode 12 85 10 [1,9,4,0,0,6,8,7,0,2,3] [] [] t55832 = true := by
  decide +kernel
def t55831 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t55831_ok : checkTreeNode 12 85 10 [1,0,4,0,0,6,8,7,0,2,3] [9] [] t55831 = true := by
  decide +kernel
def t55830 : CertTree := (.conflictDup 4 6 8 11)
theorem t55830_ok : checkTreeNode 12 85 10 [1,0,4,0,8,6,0,7,9,2,3] [] [] t55830 = true := by
  decide +kernel
def t55829 : CertTree := (.branch false t92296 [(1,t92297),(3,t92298),(8,t92299)])
theorem t55829_ok : checkTreeNode 12 85 10 [1,0,4,0,8,6,9,7,0,2,3] [] [] t55829 = true := by
  dsimp only [t55829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92296_ok,t92297_ok,t92298_ok,t92299_ok]
  decide +kernel
def t55828 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55828_ok : checkTreeNode 12 85 10 [1,0,4,9,8,6,0,7,0,2,3] [] [] t55828 = true := by
  decide +kernel
def t55827 : CertTree := (.conflictDup 0 3 4 6)
theorem t55827_ok : checkTreeNode 12 85 10 [1,9,4,0,8,6,0,7,0,2,3] [] [] t55827 = true := by
  decide +kernel
def t55826 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55826_ok : checkTreeNode 12 85 10 [1,0,4,0,8,6,0,7,0,2,3] [9] [] t55826 = true := by
  decide +kernel
def t55825 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t55825_ok : checkTreeNode 12 85 10 [1,0,4,8,0,6,0,7,9,2,3] [] [] t55825 = true := by
  decide +kernel
def t55824 : CertTree := (.branch false t92292 [(1,t92293),(4,t92294),(8,t92295)])
theorem t55824_ok : checkTreeNode 12 85 10 [1,0,4,8,0,6,9,7,0,2,3] [] [] t55824 = true := by
  dsimp only [t55824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92292_ok,t92293_ok,t92294_ok,t92295_ok]
  decide +kernel
def t55823 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55823_ok : checkTreeNode 12 85 10 [1,0,4,8,9,6,0,7,0,2,3] [] [] t55823 = true := by
  decide +kernel
def t55822 : CertTree := (.advance 0 2 t92291)
theorem t55822_ok : checkTreeNode 12 85 10 [1,9,4,8,0,6,0,7,0,2,3] [] [] t55822 = true := by
  dsimp only [t55822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92291_ok]
  decide +kernel
def t55821 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t55821_ok : checkTreeNode 12 85 10 [1,0,4,8,0,6,0,7,0,2,3] [9] [] t55821 = true := by
  decide +kernel
def t55820 : CertTree := (.branch false t92286 [(3,t92287),(4,t92288),(6,t92289),(8,t92290)])
theorem t55820_ok : checkTreeNode 12 85 10 [1,8,4,0,0,6,0,7,0,2,3] [] [] t55820 = true := by
  dsimp only [t55820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92286_ok,t92287_ok,t92288_ok,t92289_ok,t92290_ok]
  decide +kernel
def t55819 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t55819_ok : checkTreeNode 12 85 10 [1,0,4,0,0,6,7,8,9,2,3] [] [] t55819 = true := by
  decide +kernel
def t55818 : CertTree := (.conflictDup 4 6 6 8)
theorem t55818_ok : checkTreeNode 12 85 10 [1,0,4,0,9,6,7,8,0,2,3] [] [] t55818 = true := by
  decide +kernel
def t55817 : CertTree := (.conflictDup 2 4 5 7)
theorem t55817_ok : checkTreeNode 12 85 10 [1,0,4,9,0,6,7,8,0,2,3] [] [] t55817 = true := by
  decide +kernel
def t55816 : CertTree := (.conflictDup 1 3 5 7)
theorem t55816_ok : checkTreeNode 12 85 10 [1,9,4,0,0,6,7,8,0,2,3] [] [] t55816 = true := by
  decide +kernel
def t55815 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t55815_ok : checkTreeNode 12 85 10 [1,0,4,0,0,6,7,8,0,2,3] [9] [] t55815 = true := by
  decide +kernel
def t55814 : CertTree := (.conflictDup 4 6 8 11)
theorem t55814_ok : checkTreeNode 12 85 10 [1,0,4,0,8,6,7,0,9,2,3] [] [] t55814 = true := by
  decide +kernel
def t55813 : CertTree := (.branch false t92282 [(1,t92283),(3,t92284),(8,t92285)])
theorem t55813_ok : checkTreeNode 12 85 10 [1,0,4,0,8,6,7,9,0,2,3] [] [] t55813 = true := by
  dsimp only [t55813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92282_ok,t92283_ok,t92284_ok,t92285_ok]
  decide +kernel
def t55812 : CertTree := (.conflictDup 2 4 5 7)
theorem t55812_ok : checkTreeNode 12 85 10 [1,0,4,9,8,6,7,0,0,2,3] [] [] t55812 = true := by
  decide +kernel
def t55811 : CertTree := (.conflictDup 1 3 5 7)
theorem t55811_ok : checkTreeNode 12 85 10 [1,9,4,0,8,6,7,0,0,2,3] [] [] t55811 = true := by
  decide +kernel
def t55810 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t55810_ok : checkTreeNode 12 85 10 [1,0,4,0,8,6,7,0,0,2,3] [9] [] t55810 = true := by
  decide +kernel
def t55809 : CertTree := (.branch false t92278 [(1,t92279),(4,t92280),(7,t92281)])
theorem t55809_ok : checkTreeNode 12 85 10 [1,0,4,8,0,6,7,0,9,2,3] [] [] t55809 = true := by
  dsimp only [t55809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92278_ok,t92279_ok,t92280_ok,t92281_ok]
  decide +kernel
def t55808 : CertTree := (.branch false t92274 [(1,t92275),(4,t92276),(8,t92277)])
theorem t55808_ok : checkTreeNode 12 85 10 [1,0,4,8,0,6,7,9,0,2,3] [] [] t55808 = true := by
  dsimp only [t55808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92274_ok,t92275_ok,t92276_ok,t92277_ok]
  decide +kernel
def t55807 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t55807_ok : checkTreeNode 12 85 10 [1,0,4,8,9,6,7,0,0,2,3] [] [] t55807 = true := by
  decide +kernel
def t55806 : CertTree := (.conflictDup 1 3 5 7)
theorem t55806_ok : checkTreeNode 12 85 10 [1,9,4,8,0,6,7,0,0,2,3] [] [] t55806 = true := by
  decide +kernel
def t55805 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t55805_ok : checkTreeNode 12 85 10 [1,0,4,8,0,6,7,0,0,2,3] [9] [] t55805 = true := by
  decide +kernel
def t55804 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t55804_ok : checkTreeNode 12 85 10 [1,0,4,0,7,6,0,8,9,2,3] [] [] t55804 = true := by
  decide +kernel
def t55803 : CertTree := (.branch false t92270 [(1,t92271),(3,t92272),(8,t92273)])
theorem t55803_ok : checkTreeNode 12 85 10 [1,0,4,0,7,6,9,8,0,2,3] [] [] t55803 = true := by
  dsimp only [t55803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92270_ok,t92271_ok,t92272_ok,t92273_ok]
  decide +kernel
def t55802 : CertTree := (.conflictDup 2 4 4 6)
theorem t55802_ok : checkTreeNode 12 85 10 [1,0,4,9,7,6,0,8,0,2,3] [] [] t55802 = true := by
  decide +kernel
def t55801 : CertTree := (.conflictDup 1 3 4 6)
theorem t55801_ok : checkTreeNode 12 85 10 [1,9,4,0,7,6,0,8,0,2,3] [] [] t55801 = true := by
  decide +kernel
def t55800 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55800_ok : checkTreeNode 12 85 10 [1,0,4,0,7,6,0,8,0,2,3] [9] [] t55800 = true := by
  decide +kernel
def t55799 : CertTree := (.conflictDup 5 7 8 11)
theorem t55799_ok : checkTreeNode 12 85 10 [1,0,4,0,7,6,8,0,9,2,3] [] [] t55799 = true := by
  decide +kernel
def t55798 : CertTree := (.branch false t92266 [(1,t92267),(3,t92268),(8,t92269)])
theorem t55798_ok : checkTreeNode 12 85 10 [1,0,4,0,7,6,8,9,0,2,3] [] [] t55798 = true := by
  dsimp only [t55798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92266_ok,t92267_ok,t92268_ok,t92269_ok]
  decide +kernel
def t55797 : CertTree := (.conflictDup 2 4 4 6)
theorem t55797_ok : checkTreeNode 12 85 10 [1,0,4,9,7,6,8,0,0,2,3] [] [] t55797 = true := by
  decide +kernel
def t55796 : CertTree := (.conflictDup 0 3 5 7)
theorem t55796_ok : checkTreeNode 12 85 10 [1,9,4,0,7,6,8,0,0,2,3] [] [] t55796 = true := by
  decide +kernel
def t55795 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t55795_ok : checkTreeNode 12 85 10 [1,0,4,0,7,6,8,0,0,2,3] [9] [] t55795 = true := by
  decide +kernel
def t55794 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t55794_ok : checkTreeNode 12 85 10 [1,0,4,7,0,6,0,9,8,2,3] [] [] t55794 = true := by
  decide +kernel
def t55793 : CertTree := (.advance 8 10 t92265)
theorem t55793_ok : checkTreeNode 12 85 10 [1,0,4,7,0,6,9,0,8,2,3] [] [] t55793 = true := by
  dsimp only [t55793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92265_ok]
  decide +kernel
def t55792 : CertTree := (.dual 48 [(2,p 0x175c939841ca1ce4162882),(1,p 0xba641cc1ce5122082),(2,p 0xba241cc1ce5122082),(3,p 0x4511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t55792_ok : checkTreeNode 12 85 10 [1,0,4,7,9,6,0,0,8,2,3] [] [] t55792 = true := by
  decide +kernel
def t55791 : CertTree := (.conflictDup 1 3 8 11)
theorem t55791_ok : checkTreeNode 12 85 10 [1,9,4,7,0,6,0,0,8,2,3] [] [] t55791 = true := by
  decide +kernel
def t55790 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t55790_ok : checkTreeNode 12 85 10 [1,0,4,7,0,6,0,0,8,2,3] [9] [] t55790 = true := by
  decide +kernel
def t55789 : CertTree := (.conflictDup 2 4 8 10)
theorem t55789_ok : checkTreeNode 12 85 10 [1,0,4,7,0,6,0,8,9,2,3] [] [] t55789 = true := by
  decide +kernel
def t55788 : CertTree := (.branch false t92261 [(1,t92262),(4,t92263),(8,t92264)])
theorem t55788_ok : checkTreeNode 12 85 10 [1,0,4,7,0,6,9,8,0,2,3] [] [] t55788 = true := by
  dsimp only [t55788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92261_ok,t92262_ok,t92263_ok,t92264_ok]
  decide +kernel
def t55787 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55787_ok : checkTreeNode 12 85 10 [1,0,4,7,9,6,0,8,0,2,3] [] [] t55787 = true := by
  decide +kernel
def t55786 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3462902946),(1666,p 0x739c294a)] [])
theorem t55786_ok : checkTreeNode 12 85 10 [1,9,4,7,0,6,0,8,0,2,3] [] [] t55786 = true := by
  decide +kernel
def t55785 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t55785_ok : checkTreeNode 12 85 10 [1,0,4,7,0,6,0,8,0,2,3] [9] [] t55785 = true := by
  decide +kernel
def t55784 : CertTree := (.conflictDup 5 7 8 11)
theorem t55784_ok : checkTreeNode 12 85 10 [1,0,4,7,0,6,8,0,9,2,3] [] [] t55784 = true := by
  decide +kernel
def t55783 : CertTree := (.branch false t92257 [(1,t92258),(4,t92259),(8,t92260)])
theorem t55783_ok : checkTreeNode 12 85 10 [1,0,4,7,0,6,8,9,0,2,3] [] [] t55783 = true := by
  dsimp only [t55783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92257_ok,t92258_ok,t92259_ok,t92260_ok]
  decide +kernel
def t55782 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t55782_ok : checkTreeNode 12 85 10 [1,0,4,7,9,6,8,0,0,2,3] [] [] t55782 = true := by
  decide +kernel
def t55781 : CertTree := (.conflictDup 0 3 5 7)
theorem t55781_ok : checkTreeNode 12 85 10 [1,9,4,7,0,6,8,0,0,2,3] [] [] t55781 = true := by
  decide +kernel
def t55780 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t55780_ok : checkTreeNode 12 85 10 [1,0,4,7,0,6,8,0,0,2,3] [9] [] t55780 = true := by
  decide +kernel
def t55779 : CertTree := (.conflictDup 1 3 8 10)
theorem t55779_ok : checkTreeNode 12 85 10 [1,7,4,0,0,6,0,0,9,2,3] [] [] t55779 = true := by
  decide +kernel
def t55778 : CertTree := (.branch false t92252 [(3,t92253),(4,t92254),(6,t92255),(8,t92256)])
theorem t55778_ok : checkTreeNode 12 85 10 [1,7,4,0,0,6,0,9,0,2,3] [] [] t55778 = true := by
  dsimp only [t55778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92252_ok,t92253_ok,t92254_ok,t92255_ok,t92256_ok]
  decide +kernel
def t55777 : CertTree := (.dual 10000 [(3333,p 0x5c84206922106),(3334,p 0x2108162108)] [])
theorem t55777_ok : checkTreeNode 12 85 10 [1,7,4,0,0,6,9,0,0,2,3] [] [] t55777 = true := by
  decide +kernel
def t55776 : CertTree := (.dual 2 [(1,p 0x1544739c2108),(1,p 0x44739c2108)] [])
theorem t55776_ok : checkTreeNode 12 85 10 [1,7,4,0,9,6,0,0,0,2,3] [] [] t55776 = true := by
  decide +kernel
def t55775 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t55775_ok : checkTreeNode 12 85 10 [1,7,4,9,0,6,0,0,0,2,3] [] [] t55775 = true := by
  decide +kernel
def t55774 : CertTree := (.dual 48 [(2,p 0x175d724e62278c41852082902),(1,p 0x175d320e61e68a41842082102),(2,p 0x175d120e61e68841842082102),(3,p 0x174511ce61a2908),(1,p 0x111ce7162108)] [])
theorem t55774_ok : checkTreeNode 12 85 10 [1,7,4,0,0,6,0,0,0,2,3] [9] [] t55774 = true := by
  decide +kernel
def t29900 : CertTree := (.dual 10000 [(143,p 0x2e59cc44d1883122082),(571,p 0x2a41cc3cd1883122082),(1429,p 0x2239cc34b10830e1882)] [])
theorem t29900_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,0,8,7,2,3] [] [] t29900 = true := by
  decide +kernel
def t29899 : CertTree := (.advance 8 10 t55837)
theorem t29899_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,8,0,7,2,3] [] [] t29899 = true := by
  dsimp only [t29899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55837_ok]
  decide +kernel
def t29898 : CertTree := (.advance 8 10 t55836)
theorem t29898_ok : checkTreeNode 12 85 9 [1,0,4,0,8,6,0,0,7,2,3] [] [] t29898 = true := by
  dsimp only [t29898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55836_ok]
  decide +kernel
def t29897 : CertTree := (.conflictDup 2 4 8 11)
theorem t29897_ok : checkTreeNode 12 85 9 [1,0,4,8,0,6,0,0,7,2,3] [] [] t29897 = true := by
  decide +kernel
def t29896 : CertTree := (.conflictDup 1 3 8 11)
theorem t29896_ok : checkTreeNode 12 85 9 [1,8,4,0,0,6,0,0,7,2,3] [] [] t29896 = true := by
  decide +kernel
def t29895 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t29895_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,0,0,7,2,3] [8] [] t29895 = true := by
  decide +kernel
def t29894 : CertTree := (.dual 10000 [(143,p 0x2e59cc44d1883122082),(571,p 0x2a41cc3cd1883122082),(1429,p 0x2239cc34b10830e1882)] [])
theorem t29894_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,0,7,8,2,3] [] [] t29894 = true := by
  decide +kernel
def t29893 : CertTree := (.branch false t55831 [(1,t55832),(3,t55833),(4,t55834),(8,t55835)])
theorem t29893_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,8,7,0,2,3] [] [] t29893 = true := by
  dsimp only [t29893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55831_ok,t55832_ok,t55833_ok,t55834_ok,t55835_ok]
  decide +kernel
def t29892 : CertTree := (.branch false t55826 [(1,t55827),(3,t55828),(6,t55829),(8,t55830)])
theorem t29892_ok : checkTreeNode 12 85 9 [1,0,4,0,8,6,0,7,0,2,3] [] [] t29892 = true := by
  dsimp only [t29892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55826_ok,t55827_ok,t55828_ok,t55829_ok,t55830_ok]
  decide +kernel
def t29891 : CertTree := (.branch false t55821 [(1,t55822),(4,t55823),(6,t55824),(8,t55825)])
theorem t29891_ok : checkTreeNode 12 85 9 [1,0,4,8,0,6,0,7,0,2,3] [] [] t29891 = true := by
  dsimp only [t29891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55821_ok,t55822_ok,t55823_ok,t55824_ok,t55825_ok]
  decide +kernel
def t29890 : CertTree := (.advance 0 2 t55820)
theorem t29890_ok : checkTreeNode 12 85 9 [1,8,4,0,0,6,0,7,0,2,3] [] [] t29890 = true := by
  dsimp only [t29890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55820_ok]
  decide +kernel
def t29889 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t29889_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,0,7,0,2,3] [8] [] t29889 = true := by
  decide +kernel
def t29888 : CertTree := (.conflictDup 5 7 8 11)
theorem t29888_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,7,0,8,2,3] [] [] t29888 = true := by
  decide +kernel
def t29887 : CertTree := (.branch false t55815 [(1,t55816),(3,t55817),(4,t55818),(8,t55819)])
theorem t29887_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,7,8,0,2,3] [] [] t29887 = true := by
  dsimp only [t29887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55815_ok,t55816_ok,t55817_ok,t55818_ok,t55819_ok]
  decide +kernel
def t29886 : CertTree := (.branch false t55810 [(1,t55811),(3,t55812),(7,t55813),(8,t55814)])
theorem t29886_ok : checkTreeNode 12 85 9 [1,0,4,0,8,6,7,0,0,2,3] [] [] t29886 = true := by
  dsimp only [t29886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55810_ok,t55811_ok,t55812_ok,t55813_ok,t55814_ok]
  decide +kernel
def t29885 : CertTree := (.branch false t55805 [(1,t55806),(4,t55807),(7,t55808),(8,t55809)])
theorem t29885_ok : checkTreeNode 12 85 9 [1,0,4,8,0,6,7,0,0,2,3] [] [] t29885 = true := by
  dsimp only [t29885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55805_ok,t55806_ok,t55807_ok,t55808_ok,t55809_ok]
  decide +kernel
def t29884 : CertTree := (.conflictDup 0 3 5 7)
theorem t29884_ok : checkTreeNode 12 85 9 [1,8,4,0,0,6,7,0,0,2,3] [] [] t29884 = true := by
  decide +kernel
def t29883 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t29883_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,7,0,0,2,3] [8] [] t29883 = true := by
  decide +kernel
def t29882 : CertTree := (.conflictDup 4 6 8 11)
theorem t29882_ok : checkTreeNode 12 85 9 [1,0,4,0,7,6,0,0,8,2,3] [] [] t29882 = true := by
  decide +kernel
def t29881 : CertTree := (.branch false t55800 [(1,t55801),(3,t55802),(6,t55803),(8,t55804)])
theorem t29881_ok : checkTreeNode 12 85 9 [1,0,4,0,7,6,0,8,0,2,3] [] [] t29881 = true := by
  dsimp only [t29881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55800_ok,t55801_ok,t55802_ok,t55803_ok,t55804_ok]
  decide +kernel
def t29880 : CertTree := (.branch false t55795 [(1,t55796),(3,t55797),(7,t55798),(8,t55799)])
theorem t29880_ok : checkTreeNode 12 85 9 [1,0,4,0,7,6,8,0,0,2,3] [] [] t29880 = true := by
  dsimp only [t29880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55795_ok,t55796_ok,t55797_ok,t55798_ok,t55799_ok]
  decide +kernel
def t29879 : CertTree := (.dual 10001 [(60,p 0xbae990730739439c81ce3162882),(181,p 0xbae990730739439c81ce3122082),(964,p 0x2eba641cc1ce5122082),(60,p 0x2eaa641cc1ce5122082),(181,p 0x2e9a241cc1ce5122082),(120,p 0x174511ce6122082),(121,p 0x134511ce60e1882)] [])
theorem t29879_ok : checkTreeNode 12 85 9 [1,0,4,8,7,6,0,0,0,2,3] [] [] t29879 = true := by
  decide +kernel
def t29878 : CertTree := (.conflictDup 0 3 4 6)
theorem t29878_ok : checkTreeNode 12 85 9 [1,8,4,0,7,6,0,0,0,2,3] [] [] t29878 = true := by
  decide +kernel
def t29877 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t29877_ok : checkTreeNode 12 85 9 [1,0,4,0,7,6,0,0,0,2,3] [8] [] t29877 = true := by
  decide +kernel
def t29876 : CertTree := (.branch false t55790 [(1,t55791),(4,t55792),(6,t55793),(7,t55794)])
theorem t29876_ok : checkTreeNode 12 85 9 [1,0,4,7,0,6,0,0,8,2,3] [] [] t29876 = true := by
  dsimp only [t29876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55790_ok,t55791_ok,t55792_ok,t55793_ok,t55794_ok]
  decide +kernel
def t29875 : CertTree := (.branch false t55785 [(1,t55786),(4,t55787),(6,t55788),(8,t55789)])
theorem t29875_ok : checkTreeNode 12 85 9 [1,0,4,7,0,6,0,8,0,2,3] [] [] t29875 = true := by
  dsimp only [t29875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55785_ok,t55786_ok,t55787_ok,t55788_ok,t55789_ok]
  decide +kernel
def t29874 : CertTree := (.branch false t55780 [(1,t55781),(4,t55782),(7,t55783),(8,t55784)])
theorem t29874_ok : checkTreeNode 12 85 9 [1,0,4,7,0,6,8,0,0,2,3] [] [] t29874 = true := by
  dsimp only [t29874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55780_ok,t55781_ok,t55782_ok,t55783_ok,t55784_ok]
  decide +kernel
def t29873 : CertTree := (.dual 10001 [(60,p 0xbae990730739439c81ce3162882),(181,p 0xbae990730739439c81ce3122082),(964,p 0x2eba641cc1ce5122082),(60,p 0x2eaa641cc1ce5122082),(181,p 0x2e9a241cc1ce5122082),(120,p 0x174511ce6122082),(121,p 0x134511ce60e1882)] [])
theorem t29873_ok : checkTreeNode 12 85 9 [1,0,4,7,8,6,0,0,0,2,3] [] [] t29873 = true := by
  decide +kernel
def t29872 : CertTree := (.dual 10000 [(769,p 0x175511ce61a2948),(1539,p 0x5513c7398314a),(1538,p 0x1544739c294a),(3077,p 0x44739c294a)] [])
theorem t29872_ok : checkTreeNode 12 85 9 [1,8,4,7,0,6,0,0,0,2,3] [] [] t29872 = true := by
  decide +kernel
def t29871 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t29871_ok : checkTreeNode 12 85 9 [1,0,4,7,0,6,0,0,0,2,3] [8] [] t29871 = true := by
  decide +kernel
def t29870 : CertTree := (.branch false t55774 [(3,t55775),(4,t55776),(6,t55777),(7,t55778),(8,t55779)])
theorem t29870_ok : checkTreeNode 12 85 9 [1,7,4,0,0,6,0,0,0,2,3] [] [] t29870 = true := by
  dsimp only [t29870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55774_ok,t55775_ok,t55776_ok,t55777_ok,t55778_ok,t55779_ok]
  decide +kernel
def t15184 : CertTree := (.branch false t29895 [(1,t29896),(3,t29897),(4,t29898),(6,t29899),(7,t29900)])
theorem t15184_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,0,0,7,2,3] [] [] t15184 = true := by
  dsimp only [t15184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29895_ok,t29896_ok,t29897_ok,t29898_ok,t29899_ok,t29900_ok]
  decide +kernel
def t15183 : CertTree := (.branch false t29889 [(1,t29890),(3,t29891),(4,t29892),(6,t29893),(8,t29894)])
theorem t15183_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,0,7,0,2,3] [] [] t15183 = true := by
  dsimp only [t15183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29889_ok,t29890_ok,t29891_ok,t29892_ok,t29893_ok,t29894_ok]
  decide +kernel
def t15182 : CertTree := (.branch false t29883 [(1,t29884),(3,t29885),(4,t29886),(7,t29887),(8,t29888)])
theorem t15182_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,7,0,0,2,3] [] [] t15182 = true := by
  dsimp only [t15182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29883_ok,t29884_ok,t29885_ok,t29886_ok,t29887_ok,t29888_ok]
  decide +kernel
def t15181 : CertTree := (.branch false t29877 [(1,t29878),(3,t29879),(6,t29880),(7,t29881),(8,t29882)])
theorem t15181_ok : checkTreeNode 12 85 8 [1,0,4,0,7,6,0,0,0,2,3] [] [] t15181 = true := by
  dsimp only [t15181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29877_ok,t29878_ok,t29879_ok,t29880_ok,t29881_ok,t29882_ok]
  decide +kernel
def t15180 : CertTree := (.branch false t29871 [(1,t29872),(4,t29873),(6,t29874),(7,t29875),(8,t29876)])
theorem t15180_ok : checkTreeNode 12 85 8 [1,0,4,7,0,6,0,0,0,2,3] [] [] t15180 = true := by
  dsimp only [t15180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29871_ok,t29872_ok,t29873_ok,t29874_ok,t29875_ok,t29876_ok]
  decide +kernel
def t15179 : CertTree := (.advance 0 2 t29870)
theorem t15179_ok : checkTreeNode 12 85 8 [1,7,4,0,0,6,0,0,0,2,3] [] [] t15179 = true := by
  dsimp only [t15179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29870_ok]
  decide +kernel
def t15178 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t15178_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,0,0,0,2,3] [7] [] t15178 = true := by
  decide +kernel
def t7149 : CertTree := (.branch false t15178 [(1,t15179),(3,t15180),(4,t15181),(6,t15182),(7,t15183),(8,t15184)])
theorem t7149_ok : checkTreeNode 12 85 7 [1,0,4,0,0,6,0,0,0,2,3] [] [] t7149 = true := by
  dsimp only [t7149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15178_ok,t15179_ok,t15180_ok,t15181_ok,t15182_ok,t15183_ok,t15184_ok]
  decide +kernel
end Pure12L85
