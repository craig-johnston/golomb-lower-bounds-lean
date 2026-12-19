import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203499 : CertTree := (.conflictDup 4 6 8 10)
theorem t203499_ok : checkTreeNode 12 85 15 [1,8,4,0,6,10,11,7,14,2,3] [] [] t203499 = true := by
  decide +kernel
def t203498 : CertTree := (.conflictDup 2 4 6 8)
theorem t203498_ok : checkTreeNode 12 85 15 [1,8,4,14,6,10,11,7,0,2,3] [] [] t203498 = true := by
  decide +kernel
def t203497 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203497_ok : checkTreeNode 12 85 15 [1,8,4,0,6,10,11,7,0,2,3] [14] [] t203497 = true := by
  decide +kernel
def t203496 : CertTree := (.conflictDup 4 6 8 10)
theorem t203496_ok : checkTreeNode 12 85 15 [1,8,4,0,6,10,7,11,14,2,3] [] [] t203496 = true := by
  decide +kernel
def t203495 : CertTree := (.conflictDup 2 4 6 8)
theorem t203495_ok : checkTreeNode 12 85 15 [1,8,4,14,6,10,7,11,0,2,3] [] [] t203495 = true := by
  decide +kernel
def t203494 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203494_ok : checkTreeNode 12 85 15 [1,8,4,0,6,10,7,11,0,2,3] [14] [] t203494 = true := by
  decide +kernel
def t203493 : CertTree := (.conflictDup 4 6 8 10)
theorem t203493_ok : checkTreeNode 12 85 15 [1,7,4,0,6,10,13,9,14,2,3] [] [] t203493 = true := by
  decide +kernel
def t203492 : CertTree := (.conflictDup 0 5 5 8)
theorem t203492_ok : checkTreeNode 12 85 15 [1,7,4,14,6,10,13,9,0,2,3] [] [] t203492 = true := by
  decide +kernel
def t203491 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203491_ok : checkTreeNode 12 85 15 [1,7,4,0,6,10,13,9,0,2,3] [14] [] t203491 = true := by
  decide +kernel
def t190984 : CertTree := (.conflictDup 2 5 6 8)
theorem t190984_ok : checkTreeNode 12 85 14 [1,0,4,11,6,10,8,13,7,2,3] [] [] t190984 = true := by
  decide +kernel
def t190983 : CertTree := (.conflictDup 0 3 5 7)
theorem t190983_ok : checkTreeNode 12 85 14 [1,13,4,11,6,10,8,0,7,2,3] [] [] t190983 = true := by
  decide +kernel
def t190982 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t190982_ok : checkTreeNode 12 85 14 [1,0,4,11,6,10,8,0,7,2,3] [13] [] t190982 = true := by
  decide +kernel
def t190981 : CertTree := (.conflictDup 4 7 7 11)
theorem t190981_ok : checkTreeNode 12 85 14 [1,0,4,10,6,11,8,13,7,2,3] [] [] t190981 = true := by
  decide +kernel
def t190980 : CertTree := (.conflictDup 1 3 4 6)
theorem t190980_ok : checkTreeNode 12 85 14 [1,13,4,10,6,11,8,0,7,2,3] [] [] t190980 = true := by
  decide +kernel
def t190979 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t190979_ok : checkTreeNode 12 85 14 [1,0,4,10,6,11,8,0,7,2,3] [13] [] t190979 = true := by
  decide +kernel
def t190978 : CertTree := (.branch false t203497 [(3,t203498),(8,t203499)])
theorem t190978_ok : checkTreeNode 12 85 14 [1,8,4,0,6,10,11,7,0,2,3] [] [] t190978 = true := by
  dsimp only [t190978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203497_ok,t203498_ok,t203499_ok]
  decide +kernel
def t190977 : CertTree := (.branch false t203494 [(3,t203495),(8,t203496)])
theorem t190977_ok : checkTreeNode 12 85 14 [1,8,4,0,6,10,7,11,0,2,3] [] [] t190977 = true := by
  dsimp only [t190977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203494_ok,t203495_ok,t203496_ok]
  decide +kernel
def t190976 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t190976_ok : checkTreeNode 12 85 14 [1,7,4,0,6,0,10,9,13,2,3] [] [] t190976 = true := by
  decide +kernel
def t190975 : CertTree := (.conflictDup 4 6 6 8)
theorem t190975_ok : checkTreeNode 12 85 14 [1,7,4,0,6,13,10,9,0,2,3] [] [] t190975 = true := by
  decide +kernel
def t190974 : CertTree := (.conflictDup 3 5 6 8)
theorem t190974_ok : checkTreeNode 12 85 14 [1,7,4,13,6,0,10,9,0,2,3] [] [] t190974 = true := by
  decide +kernel
def t190973 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t190973_ok : checkTreeNode 12 85 14 [1,7,4,0,6,0,10,9,0,2,3] [13] [] t190973 = true := by
  decide +kernel
def t190972 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t190972_ok : checkTreeNode 12 85 14 [1,7,4,0,6,10,0,9,13,2,3] [] [] t190972 = true := by
  decide +kernel
def t190971 : CertTree := (.branch false t203491 [(3,t203492),(8,t203493)])
theorem t190971_ok : checkTreeNode 12 85 14 [1,7,4,0,6,10,13,9,0,2,3] [] [] t190971 = true := by
  dsimp only [t190971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203491_ok,t203492_ok,t203493_ok]
  decide +kernel
def t190970 : CertTree := (.dual 6 [(1,p 0x2e5a5044839839ca)] [])
theorem t190970_ok : checkTreeNode 12 85 14 [1,7,4,13,6,10,0,9,0,2,3] [] [] t190970 = true := by
  decide +kernel
def t190969 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t190969_ok : checkTreeNode 12 85 14 [1,7,4,0,6,10,0,9,0,2,3] [13] [] t190969 = true := by
  decide +kernel
def t190968 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t190968_ok : checkTreeNode 12 85 14 [1,7,4,0,6,0,9,10,13,2,3] [] [] t190968 = true := by
  decide +kernel
def t190967 : CertTree := (.conflictDup 4 6 6 8)
theorem t190967_ok : checkTreeNode 12 85 14 [1,7,4,0,6,13,9,10,0,2,3] [] [] t190967 = true := by
  decide +kernel
def t190966 : CertTree := (.conflictDup 3 5 6 8)
theorem t190966_ok : checkTreeNode 12 85 14 [1,7,4,13,6,0,9,10,0,2,3] [] [] t190966 = true := by
  decide +kernel
def t190965 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t190965_ok : checkTreeNode 12 85 14 [1,7,4,0,6,0,9,10,0,2,3] [13] [] t190965 = true := by
  decide +kernel
def t166060 : CertTree := (.branch false t190982 [(1,t190983),(7,t190984)])
theorem t166060_ok : checkTreeNode 12 85 13 [1,0,4,11,6,10,8,0,7,2,3] [] [] t166060 = true := by
  dsimp only [t166060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190982_ok,t190983_ok,t190984_ok]
  decide +kernel
def t166059 : CertTree := (.branch false t190979 [(1,t190980),(7,t190981)])
theorem t166059_ok : checkTreeNode 12 85 13 [1,0,4,10,6,11,8,0,7,2,3] [] [] t166059 = true := by
  dsimp only [t166059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190979_ok,t190980_ok,t190981_ok]
  decide +kernel
def t166058 : CertTree := (.conflictDup 4 6 8 11)
theorem t166058_ok : checkTreeNode 12 85 13 [1,9,4,0,6,11,8,7,12,2,3] [] [] t166058 = true := by
  decide +kernel
def t166057 : CertTree := (.conflictDup 0 4 5 8)
theorem t166057_ok : checkTreeNode 12 85 13 [1,9,4,12,6,11,8,7,0,2,3] [] [] t166057 = true := by
  decide +kernel
def t166056 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t166056_ok : checkTreeNode 12 85 13 [1,9,4,0,6,11,8,7,0,2,3] [12] [] t166056 = true := by
  decide +kernel
def t166055 : CertTree := (.advance 0 3 t190978)
theorem t166055_ok : checkTreeNode 12 85 13 [1,8,4,0,6,10,11,7,0,2,3] [] [] t166055 = true := by
  dsimp only [t166055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190978_ok]
  decide +kernel
def t166054 : CertTree := (.conflictDup 4 6 8 11)
theorem t166054_ok : checkTreeNode 12 85 13 [1,9,4,0,6,11,7,8,12,2,3] [] [] t166054 = true := by
  decide +kernel
def t166053 : CertTree := (.conflictDup 0 4 5 8)
theorem t166053_ok : checkTreeNode 12 85 13 [1,9,4,12,6,11,7,8,0,2,3] [] [] t166053 = true := by
  decide +kernel
def t166052 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t166052_ok : checkTreeNode 12 85 13 [1,9,4,0,6,11,7,8,0,2,3] [12] [] t166052 = true := by
  decide +kernel
def t166051 : CertTree := (.advance 0 3 t190977)
theorem t166051_ok : checkTreeNode 12 85 13 [1,8,4,0,6,10,7,11,0,2,3] [] [] t166051 = true := by
  dsimp only [t166051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190977_ok]
  decide +kernel
def t166050 : CertTree := (.conflictDup 6 8 8 11)
theorem t166050_ok : checkTreeNode 12 85 13 [1,10,4,0,6,7,9,8,12,2,3] [] [] t166050 = true := by
  decide +kernel
def t166049 : CertTree := (.conflictDup 2 4 5 7)
theorem t166049_ok : checkTreeNode 12 85 13 [1,10,4,12,6,7,9,8,0,2,3] [] [] t166049 = true := by
  decide +kernel
def t166048 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t166048_ok : checkTreeNode 12 85 13 [1,10,4,0,6,7,9,8,0,2,3] [12] [] t166048 = true := by
  decide +kernel
def t166047 : CertTree := (.branch false t190973 [(3,t190974),(5,t190975),(8,t190976)])
theorem t166047_ok : checkTreeNode 12 85 13 [1,7,4,0,6,0,10,9,0,2,3] [] [] t166047 = true := by
  dsimp only [t166047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190973_ok,t190974_ok,t190975_ok,t190976_ok]
  decide +kernel
def t166046 : CertTree := (.branch false t190969 [(3,t190970),(6,t190971),(8,t190972)])
theorem t166046_ok : checkTreeNode 12 85 13 [1,7,4,0,6,10,0,9,0,2,3] [] [] t166046 = true := by
  dsimp only [t166046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190969_ok,t190970_ok,t190971_ok,t190972_ok]
  decide +kernel
def t166045 : CertTree := (.branch false t190965 [(3,t190966),(5,t190967),(8,t190968)])
theorem t166045_ok : checkTreeNode 12 85 13 [1,7,4,0,6,0,9,10,0,2,3] [] [] t166045 = true := by
  dsimp only [t166045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190965_ok,t190966_ok,t190967_ok,t190968_ok]
  decide +kernel
def t129968 : CertTree := (.conflictDup 5 7 7 9)
theorem t129968_ok : checkTreeNode 12 85 12 [1,0,4,0,6,10,8,11,7,2,3] [] [] t129968 = true := by
  decide +kernel
def t129967 : CertTree := (.advance 8 11 t166060)
theorem t129967_ok : checkTreeNode 12 85 12 [1,0,4,11,6,10,8,0,7,2,3] [] [] t129967 = true := by
  dsimp only [t129967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166060_ok]
  decide +kernel
def t129966 : CertTree := (.conflictDup 0 2 8 11)
theorem t129966_ok : checkTreeNode 12 85 12 [1,11,4,0,6,10,8,0,7,2,3] [] [] t129966 = true := by
  decide +kernel
def t129965 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t129965_ok : checkTreeNode 12 85 12 [1,0,4,0,6,10,8,0,7,2,3] [11] [] t129965 = true := by
  decide +kernel
def t129964 : CertTree := (.conflictDup 2 5 7 10)
theorem t129964_ok : checkTreeNode 12 85 12 [1,0,4,10,6,0,8,11,7,2,3] [] [] t129964 = true := by
  decide +kernel
def t129963 : CertTree := (.advance 8 11 t166059)
theorem t129963_ok : checkTreeNode 12 85 12 [1,0,4,10,6,11,8,0,7,2,3] [] [] t129963 = true := by
  dsimp only [t129963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166059_ok]
  decide +kernel
def t129962 : CertTree := (.conflictDup 0 2 8 11)
theorem t129962_ok : checkTreeNode 12 85 12 [1,11,4,10,6,0,8,0,7,2,3] [] [] t129962 = true := by
  decide +kernel
def t129961 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t129961_ok : checkTreeNode 12 85 12 [1,0,4,10,6,0,8,0,7,2,3] [11] [] t129961 = true := by
  decide +kernel
def t129960 : CertTree := (.conflictDup 5 7 7 9)
theorem t129960_ok : checkTreeNode 12 85 12 [1,0,4,0,6,8,10,11,7,2,3] [] [] t129960 = true := by
  decide +kernel
def t129959 : CertTree := (.dual 4 [(1,p 0x1521070e1882)] [])
theorem t129959_ok : checkTreeNode 12 85 12 [1,0,4,11,6,8,10,0,7,2,3] [] [] t129959 = true := by
  decide +kernel
def t129958 : CertTree := (.conflictDup 0 2 8 11)
theorem t129958_ok : checkTreeNode 12 85 12 [1,11,4,0,6,8,10,0,7,2,3] [] [] t129958 = true := by
  decide +kernel
def t129957 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t129957_ok : checkTreeNode 12 85 12 [1,0,4,0,6,8,10,0,7,2,3] [11] [] t129957 = true := by
  decide +kernel
def t129956 : CertTree := (.conflictDup 1 3 8 10)
theorem t129956_ok : checkTreeNode 12 85 12 [1,9,4,0,6,0,8,7,11,2,3] [] [] t129956 = true := by
  decide +kernel
def t129955 : CertTree := (.branch false t166056 [(3,t166057),(8,t166058)])
theorem t129955_ok : checkTreeNode 12 85 12 [1,9,4,0,6,11,8,7,0,2,3] [] [] t129955 = true := by
  dsimp only [t129955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166056_ok,t166057_ok,t166058_ok]
  decide +kernel
def t129954 : CertTree := (.conflictDup 2 4 6 8)
theorem t129954_ok : checkTreeNode 12 85 12 [1,9,4,11,6,0,8,7,0,2,3] [] [] t129954 = true := by
  decide +kernel
def t129953 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t129953_ok : checkTreeNode 12 85 12 [1,9,4,0,6,0,8,7,0,2,3] [11] [] t129953 = true := by
  decide +kernel
def t129952 : CertTree := (.conflictDup 0 3 8 10)
theorem t129952_ok : checkTreeNode 12 85 12 [1,8,4,0,6,0,10,7,11,2,3] [] [] t129952 = true := by
  decide +kernel
def t129951 : CertTree := (.conflictDup 4 6 6 8)
theorem t129951_ok : checkTreeNode 12 85 12 [1,8,4,0,6,11,10,7,0,2,3] [] [] t129951 = true := by
  decide +kernel
def t129950 : CertTree := (.conflictDup 3 5 6 8)
theorem t129950_ok : checkTreeNode 12 85 12 [1,8,4,11,6,0,10,7,0,2,3] [] [] t129950 = true := by
  decide +kernel
def t129949 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t129949_ok : checkTreeNode 12 85 12 [1,8,4,0,6,0,10,7,0,2,3] [11] [] t129949 = true := by
  decide +kernel
def t129948 : CertTree := (.conflictDup 4 6 8 11)
theorem t129948_ok : checkTreeNode 12 85 12 [1,8,4,0,6,10,0,7,11,2,3] [] [] t129948 = true := by
  decide +kernel
def t129947 : CertTree := (.advance 1 3 t166055)
theorem t129947_ok : checkTreeNode 12 85 12 [1,8,4,0,6,10,11,7,0,2,3] [] [] t129947 = true := by
  dsimp only [t129947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166055_ok]
  decide +kernel
def t129946 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc),(3333,p 0x39ce)] [])
theorem t129946_ok : checkTreeNode 12 85 12 [1,8,4,11,6,10,0,7,0,2,3] [] [] t129946 = true := by
  decide +kernel
def t129945 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129945_ok : checkTreeNode 12 85 12 [1,8,4,0,6,10,0,7,0,2,3] [11] [] t129945 = true := by
  decide +kernel
def t129944 : CertTree := (.dual 10002 [(311,p 0xf1883162882),(709,p 0xd1483122082),(112,p 0xb1483122082),(74,p 0xb14830e1882),(324,p 0x910830e1882),(249,p 0xe1882)] [])
theorem t129944_ok : checkTreeNode 12 85 12 [1,0,4,0,6,9,7,11,8,2,3] [] [] t129944 = true := by
  decide +kernel
def t129943 : CertTree := (.conflictDup 2 4 4 6)
theorem t129943_ok : checkTreeNode 12 85 12 [1,0,4,11,6,9,7,0,8,2,3] [] [] t129943 = true := by
  decide +kernel
def t129942 : CertTree := (.conflictDup 0 3 5 7)
theorem t129942_ok : checkTreeNode 12 85 12 [1,11,4,0,6,9,7,0,8,2,3] [] [] t129942 = true := by
  decide +kernel
def t129941 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t129941_ok : checkTreeNode 12 85 12 [1,0,4,0,6,9,7,0,8,2,3] [11] [] t129941 = true := by
  decide +kernel
def t129940 : CertTree := (.conflictDup 1 3 8 10)
theorem t129940_ok : checkTreeNode 12 85 12 [1,9,4,0,6,0,7,8,11,2,3] [] [] t129940 = true := by
  decide +kernel
def t129939 : CertTree := (.branch false t166052 [(3,t166053),(8,t166054)])
theorem t129939_ok : checkTreeNode 12 85 12 [1,9,4,0,6,11,7,8,0,2,3] [] [] t129939 = true := by
  dsimp only [t129939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166052_ok,t166053_ok,t166054_ok]
  decide +kernel
def t129938 : CertTree := (.conflictDup 2 4 6 8)
theorem t129938_ok : checkTreeNode 12 85 12 [1,9,4,11,6,0,7,8,0,2,3] [] [] t129938 = true := by
  decide +kernel
def t129937 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t129937_ok : checkTreeNode 12 85 12 [1,9,4,0,6,0,7,8,0,2,3] [11] [] t129937 = true := by
  decide +kernel
def t129936 : CertTree := (.conflictDup 0 3 8 10)
theorem t129936_ok : checkTreeNode 12 85 12 [1,8,4,0,6,0,7,10,11,2,3] [] [] t129936 = true := by
  decide +kernel
def t129935 : CertTree := (.conflictDup 4 6 6 8)
theorem t129935_ok : checkTreeNode 12 85 12 [1,8,4,0,6,11,7,10,0,2,3] [] [] t129935 = true := by
  decide +kernel
def t129934 : CertTree := (.conflictDup 3 5 6 8)
theorem t129934_ok : checkTreeNode 12 85 12 [1,8,4,11,6,0,7,10,0,2,3] [] [] t129934 = true := by
  decide +kernel
def t129933 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t129933_ok : checkTreeNode 12 85 12 [1,8,4,0,6,0,7,10,0,2,3] [11] [] t129933 = true := by
  decide +kernel
def t129932 : CertTree := (.conflictDup 4 6 8 11)
theorem t129932_ok : checkTreeNode 12 85 12 [1,8,4,0,6,10,7,0,11,2,3] [] [] t129932 = true := by
  decide +kernel
def t129931 : CertTree := (.advance 1 3 t166051)
theorem t129931_ok : checkTreeNode 12 85 12 [1,8,4,0,6,10,7,11,0,2,3] [] [] t129931 = true := by
  dsimp only [t129931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166051_ok]
  decide +kernel
def t129930 : CertTree := (.conflictDup 3 5 5 7)
theorem t129930_ok : checkTreeNode 12 85 12 [1,8,4,11,6,10,7,0,0,2,3] [] [] t129930 = true := by
  decide +kernel
def t129929 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t129929_ok : checkTreeNode 12 85 12 [1,8,4,0,6,10,7,0,0,2,3] [11] [] t129929 = true := by
  decide +kernel
def t129928 : CertTree := (.branch false t166048 [(3,t166049),(8,t166050)])
theorem t129928_ok : checkTreeNode 12 85 12 [1,10,4,0,6,7,9,8,0,2,3] [] [] t129928 = true := by
  dsimp only [t129928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166048_ok,t166049_ok,t166050_ok]
  decide +kernel
def t129927 : CertTree := (.advance 0 3 t166047)
theorem t129927_ok : checkTreeNode 12 85 12 [1,7,4,0,6,0,10,9,0,2,3] [] [] t129927 = true := by
  dsimp only [t129927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166047_ok]
  decide +kernel
def t129926 : CertTree := (.advance 0 3 t166046)
theorem t129926_ok : checkTreeNode 12 85 12 [1,7,4,0,6,10,0,9,0,2,3] [] [] t129926 = true := by
  dsimp only [t129926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166046_ok]
  decide +kernel
def t129925 : CertTree := (.advance 0 3 t166045)
theorem t129925_ok : checkTreeNode 12 85 12 [1,7,4,0,6,0,9,10,0,2,3] [] [] t129925 = true := by
  dsimp only [t129925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166045_ok]
  decide +kernel
def t92251 : CertTree := (.dual 10003 [(357,p 0x990628d1483122082),(1072,p 0x88e628d1483122082),(357,p 0xd18c50a1082),(357,p 0xa1082)] [])
theorem t92251_ok : checkTreeNode 12 85 11 [1,0,4,0,6,0,8,10,7,2,3] [] [] t92251 = true := by
  decide +kernel
def t92250 : CertTree := (.branch false t129965 [(1,t129966),(3,t129967),(7,t129968)])
theorem t92250_ok : checkTreeNode 12 85 11 [1,0,4,0,6,10,8,0,7,2,3] [] [] t92250 = true := by
  dsimp only [t92250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129965_ok,t129966_ok,t129967_ok,t129968_ok]
  decide +kernel
def t92249 : CertTree := (.branch false t129961 [(1,t129962),(5,t129963),(7,t129964)])
theorem t92249_ok : checkTreeNode 12 85 11 [1,0,4,10,6,0,8,0,7,2,3] [] [] t92249 = true := by
  dsimp only [t92249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129961_ok,t129962_ok,t129963_ok,t129964_ok]
  decide +kernel
def t92248 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t92248_ok : checkTreeNode 12 85 11 [1,10,4,0,6,0,8,0,7,2,3] [] [] t92248 = true := by
  decide +kernel
def t92247 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t92247_ok : checkTreeNode 12 85 11 [1,0,4,0,6,0,8,0,7,2,3] [10] [] t92247 = true := by
  decide +kernel
def t92246 : CertTree := (.dual 4 [(1,p 0x111ce60e728b14830e1882)] [])
theorem t92246_ok : checkTreeNode 12 85 11 [1,0,4,0,6,8,0,10,7,2,3] [] [] t92246 = true := by
  decide +kernel
def t92245 : CertTree := (.branch false t129957 [(1,t129958),(3,t129959),(7,t129960)])
theorem t92245_ok : checkTreeNode 12 85 11 [1,0,4,0,6,8,10,0,7,2,3] [] [] t92245 = true := by
  dsimp only [t92245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129957_ok,t129958_ok,t129959_ok,t129960_ok]
  decide +kernel
def t92244 : CertTree := (.conflictDup 2 4 4 6)
theorem t92244_ok : checkTreeNode 12 85 11 [1,0,4,10,6,8,0,0,7,2,3] [] [] t92244 = true := by
  decide +kernel
def t92243 : CertTree := (.conflictDup 1 3 4 6)
theorem t92243_ok : checkTreeNode 12 85 11 [1,10,4,0,6,8,0,0,7,2,3] [] [] t92243 = true := by
  decide +kernel
def t92242 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t92242_ok : checkTreeNode 12 85 11 [1,0,4,0,6,8,0,0,7,2,3] [10] [] t92242 = true := by
  decide +kernel
def t92241 : CertTree := (.branch false t129953 [(3,t129954),(5,t129955),(8,t129956)])
theorem t92241_ok : checkTreeNode 12 85 11 [1,9,4,0,6,0,8,7,0,2,3] [] [] t92241 = true := by
  dsimp only [t92241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129953_ok,t129954_ok,t129955_ok,t129956_ok]
  decide +kernel
def t92240 : CertTree := (.conflictDup 5 7 7 9)
theorem t92240_ok : checkTreeNode 12 85 11 [1,0,4,0,6,8,9,7,10,2,3] [] [] t92240 = true := by
  decide +kernel
def t92239 : CertTree := (.conflictDup 3 5 6 8)
theorem t92239_ok : checkTreeNode 12 85 11 [1,0,4,10,6,8,9,7,0,2,3] [] [] t92239 = true := by
  decide +kernel
def t92238 : CertTree := (.conflictDup 1 3 4 6)
theorem t92238_ok : checkTreeNode 12 85 11 [1,10,4,0,6,8,9,7,0,2,3] [] [] t92238 = true := by
  decide +kernel
def t92237 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92237_ok : checkTreeNode 12 85 11 [1,0,4,0,6,8,9,7,0,2,3] [10] [] t92237 = true := by
  decide +kernel
def t92236 : CertTree := (.conflictDup 1 3 8 10)
theorem t92236_ok : checkTreeNode 12 85 11 [1,8,4,0,6,0,0,7,10,2,3] [] [] t92236 = true := by
  decide +kernel
def t92235 : CertTree := (.branch false t129949 [(3,t129950),(5,t129951),(8,t129952)])
theorem t92235_ok : checkTreeNode 12 85 11 [1,8,4,0,6,0,10,7,0,2,3] [] [] t92235 = true := by
  dsimp only [t92235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129949_ok,t129950_ok,t129951_ok,t129952_ok]
  decide +kernel
def t92234 : CertTree := (.branch false t129945 [(3,t129946),(6,t129947),(8,t129948)])
theorem t92234_ok : checkTreeNode 12 85 11 [1,8,4,0,6,10,0,7,0,2,3] [] [] t92234 = true := by
  dsimp only [t92234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129945_ok,t129946_ok,t129947_ok,t129948_ok]
  decide +kernel
def t92233 : CertTree := (.dual 8 [(1,p 0x172d282a89062863103186)] [])
theorem t92233_ok : checkTreeNode 12 85 11 [1,8,4,10,6,0,0,7,0,2,3] [] [] t92233 = true := by
  decide +kernel
def t92232 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t92232_ok : checkTreeNode 12 85 11 [1,8,4,0,6,0,0,7,0,2,3] [10] [] t92232 = true := by
  decide +kernel
def t92231 : CertTree := (.branch false t129941 [(1,t129942),(3,t129943),(7,t129944)])
theorem t92231_ok : checkTreeNode 12 85 11 [1,0,4,0,6,9,7,0,8,2,3] [] [] t92231 = true := by
  dsimp only [t92231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129941_ok,t129942_ok,t129943_ok,t129944_ok]
  decide +kernel
def t92230 : CertTree := (.branch false t129937 [(3,t129938),(5,t129939),(8,t129940)])
theorem t92230_ok : checkTreeNode 12 85 11 [1,9,4,0,6,0,7,8,0,2,3] [] [] t92230 = true := by
  dsimp only [t92230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129937_ok,t129938_ok,t129939_ok,t129940_ok]
  decide +kernel
def t92229 : CertTree := (.conflictDup 5 7 8 11)
theorem t92229_ok : checkTreeNode 12 85 11 [1,0,4,0,6,8,7,9,10,2,3] [] [] t92229 = true := by
  decide +kernel
def t92228 : CertTree := (.conflictDup 3 5 6 8)
theorem t92228_ok : checkTreeNode 12 85 11 [1,0,4,10,6,8,7,9,0,2,3] [] [] t92228 = true := by
  decide +kernel
def t92227 : CertTree := (.conflictDup 0 3 5 7)
theorem t92227_ok : checkTreeNode 12 85 11 [1,10,4,0,6,8,7,9,0,2,3] [] [] t92227 = true := by
  decide +kernel
def t92226 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92226_ok : checkTreeNode 12 85 11 [1,0,4,0,6,8,7,9,0,2,3] [10] [] t92226 = true := by
  decide +kernel
def t92225 : CertTree := (.conflictDup 1 3 8 10)
theorem t92225_ok : checkTreeNode 12 85 11 [1,8,4,0,6,0,7,0,10,2,3] [] [] t92225 = true := by
  decide +kernel
def t92224 : CertTree := (.branch false t129933 [(3,t129934),(5,t129935),(8,t129936)])
theorem t92224_ok : checkTreeNode 12 85 11 [1,8,4,0,6,0,7,10,0,2,3] [] [] t92224 = true := by
  dsimp only [t92224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129933_ok,t129934_ok,t129935_ok,t129936_ok]
  decide +kernel
def t92223 : CertTree := (.branch false t129929 [(3,t129930),(7,t129931),(8,t129932)])
theorem t92223_ok : checkTreeNode 12 85 11 [1,8,4,0,6,10,7,0,0,2,3] [] [] t92223 = true := by
  dsimp only [t92223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129929_ok,t129930_ok,t129931_ok,t129932_ok]
  decide +kernel
def t92222 : CertTree := (.dual 10002 [(556,p 0x175ca41c89062873103186),(555,p 0xbae4a0e4473143188),(556,p 0x5d121071e318a)] [])
theorem t92222_ok : checkTreeNode 12 85 11 [1,8,4,10,6,0,7,0,0,2,3] [] [] t92222 = true := by
  decide +kernel
def t92221 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t92221_ok : checkTreeNode 12 85 11 [1,8,4,0,6,0,7,0,0,2,3] [10] [] t92221 = true := by
  decide +kernel
def t92220 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t92220_ok : checkTreeNode 12 85 11 [1,0,4,0,6,7,9,8,10,2,3] [] [] t92220 = true := by
  decide +kernel
def t92219 : CertTree := (.conflictDup 3 5 5 7)
theorem t92219_ok : checkTreeNode 12 85 11 [1,0,4,10,6,7,9,8,0,2,3] [] [] t92219 = true := by
  decide +kernel
def t92218 : CertTree := (.advance 0 2 t129928)
theorem t92218_ok : checkTreeNode 12 85 11 [1,10,4,0,6,7,9,8,0,2,3] [] [] t92218 = true := by
  dsimp only [t92218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129928_ok]
  decide +kernel
def t92217 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92217_ok : checkTreeNode 12 85 11 [1,0,4,0,6,7,9,8,0,2,3] [10] [] t92217 = true := by
  decide +kernel
def t92216 : CertTree := (.conflictDup 4 7 7 10)
theorem t92216_ok : checkTreeNode 12 85 11 [1,0,4,0,6,7,8,10,9,2,3] [] [] t92216 = true := by
  decide +kernel
def t92215 : CertTree := (.conflictDup 2 4 8 11)
theorem t92215_ok : checkTreeNode 12 85 11 [1,0,4,10,6,7,8,0,9,2,3] [] [] t92215 = true := by
  decide +kernel
def t92214 : CertTree := (.conflictDup 1 3 8 11)
theorem t92214_ok : checkTreeNode 12 85 11 [1,10,4,0,6,7,8,0,9,2,3] [] [] t92214 = true := by
  decide +kernel
def t92213 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t92213_ok : checkTreeNode 12 85 11 [1,0,4,0,6,7,8,0,9,2,3] [10] [] t92213 = true := by
  decide +kernel
def t92212 : CertTree := (.conflictDup 5 7 8 11)
theorem t92212_ok : checkTreeNode 12 85 11 [1,0,4,0,6,7,8,9,10,2,3] [] [] t92212 = true := by
  decide +kernel
def t92211 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t92211_ok : checkTreeNode 12 85 11 [1,0,4,10,6,7,8,9,0,2,3] [] [] t92211 = true := by
  decide +kernel
def t92210 : CertTree := (.conflictDup 0 3 5 7)
theorem t92210_ok : checkTreeNode 12 85 11 [1,10,4,0,6,7,8,9,0,2,3] [] [] t92210 = true := by
  decide +kernel
def t92209 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92209_ok : checkTreeNode 12 85 11 [1,0,4,0,6,7,8,9,0,2,3] [10] [] t92209 = true := by
  decide +kernel
def t92208 : CertTree := (.conflictDup 0 3 8 10)
theorem t92208_ok : checkTreeNode 12 85 11 [1,7,4,0,6,0,0,9,10,2,3] [] [] t92208 = true := by
  decide +kernel
def t92207 : CertTree := (.advance 1 3 t129927)
theorem t92207_ok : checkTreeNode 12 85 11 [1,7,4,0,6,0,10,9,0,2,3] [] [] t92207 = true := by
  dsimp only [t92207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129927_ok]
  decide +kernel
def t92206 : CertTree := (.advance 1 3 t129926)
theorem t92206_ok : checkTreeNode 12 85 11 [1,7,4,0,6,10,0,9,0,2,3] [] [] t92206 = true := by
  dsimp only [t92206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129926_ok]
  decide +kernel
def t92205 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t92205_ok : checkTreeNode 12 85 11 [1,7,4,10,6,0,0,9,0,2,3] [] [] t92205 = true := by
  decide +kernel
def t92204 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t92204_ok : checkTreeNode 12 85 11 [1,7,4,0,6,0,0,9,0,2,3] [10] [] t92204 = true := by
  decide +kernel
def t92203 : CertTree := (.conflictDup 0 3 8 10)
theorem t92203_ok : checkTreeNode 12 85 11 [1,7,4,0,6,0,9,0,10,2,3] [] [] t92203 = true := by
  decide +kernel
def t92202 : CertTree := (.advance 1 3 t129925)
theorem t92202_ok : checkTreeNode 12 85 11 [1,7,4,0,6,0,9,10,0,2,3] [] [] t92202 = true := by
  dsimp only [t92202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129925_ok]
  decide +kernel
def t92201 : CertTree := (.dual 10000 [(3333,p 0x5d12107162106),(3334,p 0x4210)] [])
theorem t92201_ok : checkTreeNode 12 85 11 [1,7,4,0,6,10,9,0,0,2,3] [] [] t92201 = true := by
  decide +kernel
def t92200 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t92200_ok : checkTreeNode 12 85 11 [1,7,4,10,6,0,9,0,0,2,3] [] [] t92200 = true := by
  decide +kernel
def t92199 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t92199_ok : checkTreeNode 12 85 11 [1,7,4,0,6,0,9,0,0,2,3] [10] [] t92199 = true := by
  decide +kernel
def t55773 : CertTree := (.branch false t92247 [(1,t92248),(3,t92249),(5,t92250),(7,t92251)])
theorem t55773_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,8,0,7,2,3] [] [] t55773 = true := by
  dsimp only [t55773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92247_ok,t92248_ok,t92249_ok,t92250_ok,t92251_ok]
  decide +kernel
def t55772 : CertTree := (.branch false t92242 [(1,t92243),(3,t92244),(6,t92245),(7,t92246)])
theorem t55772_ok : checkTreeNode 12 85 10 [1,0,4,0,6,8,0,0,7,2,3] [] [] t55772 = true := by
  dsimp only [t55772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92242_ok,t92243_ok,t92244_ok,t92245_ok,t92246_ok]
  decide +kernel
def t55771 : CertTree := (.dual 8 [(1,p 0x78e628b14830e1882),(1,p 0x78c628b10830e1882),(1,p 0x63182108)] [])
theorem t55771_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,8,7,9,2,3] [] [] t55771 = true := by
  decide +kernel
def t55770 : CertTree := (.conflictDup 4 6 6 8)
theorem t55770_ok : checkTreeNode 12 85 10 [1,0,4,0,6,9,8,7,0,2,3] [] [] t55770 = true := by
  decide +kernel
def t55769 : CertTree := (.conflictDup 3 5 6 8)
theorem t55769_ok : checkTreeNode 12 85 10 [1,0,4,9,6,0,8,7,0,2,3] [] [] t55769 = true := by
  decide +kernel
def t55768 : CertTree := (.advance 0 2 t92241)
theorem t55768_ok : checkTreeNode 12 85 10 [1,9,4,0,6,0,8,7,0,2,3] [] [] t55768 = true := by
  dsimp only [t55768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92241_ok]
  decide +kernel
def t55767 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55767_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,8,7,0,2,3] [9] [] t55767 = true := by
  decide +kernel
def t55766 : CertTree := (.conflictDup 4 6 8 11)
theorem t55766_ok : checkTreeNode 12 85 10 [1,0,4,0,6,8,0,7,9,2,3] [] [] t55766 = true := by
  decide +kernel
def t55765 : CertTree := (.branch false t92237 [(1,t92238),(3,t92239),(8,t92240)])
theorem t55765_ok : checkTreeNode 12 85 10 [1,0,4,0,6,8,9,7,0,2,3] [] [] t55765 = true := by
  dsimp only [t55765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92237_ok,t92238_ok,t92239_ok,t92240_ok]
  decide +kernel
def t55764 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55764_ok : checkTreeNode 12 85 10 [1,0,4,9,6,8,0,7,0,2,3] [] [] t55764 = true := by
  decide +kernel
def t55763 : CertTree := (.conflictDup 0 3 4 6)
theorem t55763_ok : checkTreeNode 12 85 10 [1,9,4,0,6,8,0,7,0,2,3] [] [] t55763 = true := by
  decide +kernel
def t55762 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55762_ok : checkTreeNode 12 85 10 [1,0,4,0,6,8,0,7,0,2,3] [9] [] t55762 = true := by
  decide +kernel
def t55761 : CertTree := (.branch false t92232 [(3,t92233),(5,t92234),(6,t92235),(8,t92236)])
theorem t55761_ok : checkTreeNode 12 85 10 [1,8,4,0,6,0,0,7,0,2,3] [] [] t55761 = true := by
  dsimp only [t55761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92232_ok,t92233_ok,t92234_ok,t92235_ok,t92236_ok]
  decide +kernel
def t55760 : CertTree := (.dual 8 [(1,p 0x78e628b14830e1882),(1,p 0x78c628b10830e1882),(1,p 0x63182108)] [])
theorem t55760_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,7,9,8,2,3] [] [] t55760 = true := by
  decide +kernel
def t55759 : CertTree := (.advance 8 10 t92231)
theorem t55759_ok : checkTreeNode 12 85 10 [1,0,4,0,6,9,7,0,8,2,3] [] [] t55759 = true := by
  dsimp only [t55759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92231_ok]
  decide +kernel
def t55758 : CertTree := (.conflictDup 2 4 8 11)
theorem t55758_ok : checkTreeNode 12 85 10 [1,0,4,9,6,0,7,0,8,2,3] [] [] t55758 = true := by
  decide +kernel
def t55757 : CertTree := (.conflictDup 1 3 8 11)
theorem t55757_ok : checkTreeNode 12 85 10 [1,9,4,0,6,0,7,0,8,2,3] [] [] t55757 = true := by
  decide +kernel
def t55756 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t55756_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,7,0,8,2,3] [9] [] t55756 = true := by
  decide +kernel
def t55755 : CertTree := (.dual 8 [(1,p 0x78e628b14830e1882),(1,p 0x78c628b10830e1882),(1,p 0x63182108)] [])
theorem t55755_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,7,8,9,2,3] [] [] t55755 = true := by
  decide +kernel
def t55754 : CertTree := (.conflictDup 4 6 6 8)
theorem t55754_ok : checkTreeNode 12 85 10 [1,0,4,0,6,9,7,8,0,2,3] [] [] t55754 = true := by
  decide +kernel
def t55753 : CertTree := (.conflictDup 3 5 6 8)
theorem t55753_ok : checkTreeNode 12 85 10 [1,0,4,9,6,0,7,8,0,2,3] [] [] t55753 = true := by
  decide +kernel
def t55752 : CertTree := (.advance 0 2 t92230)
theorem t55752_ok : checkTreeNode 12 85 10 [1,9,4,0,6,0,7,8,0,2,3] [] [] t55752 = true := by
  dsimp only [t55752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92230_ok]
  decide +kernel
def t55751 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55751_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,7,8,0,2,3] [9] [] t55751 = true := by
  decide +kernel
def t55750 : CertTree := (.conflictDup 4 6 8 11)
theorem t55750_ok : checkTreeNode 12 85 10 [1,0,4,0,6,8,7,0,9,2,3] [] [] t55750 = true := by
  decide +kernel
def t55749 : CertTree := (.branch false t92226 [(1,t92227),(3,t92228),(8,t92229)])
theorem t55749_ok : checkTreeNode 12 85 10 [1,0,4,0,6,8,7,9,0,2,3] [] [] t55749 = true := by
  dsimp only [t55749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92226_ok,t92227_ok,t92228_ok,t92229_ok]
  decide +kernel
def t55748 : CertTree := (.conflictDup 3 5 5 7)
theorem t55748_ok : checkTreeNode 12 85 10 [1,0,4,9,6,8,7,0,0,2,3] [] [] t55748 = true := by
  decide +kernel
def t55747 : CertTree := (.conflictDup 0 3 4 6)
theorem t55747_ok : checkTreeNode 12 85 10 [1,9,4,0,6,8,7,0,0,2,3] [] [] t55747 = true := by
  decide +kernel
def t55746 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t55746_ok : checkTreeNode 12 85 10 [1,0,4,0,6,8,7,0,0,2,3] [9] [] t55746 = true := by
  decide +kernel
def t55745 : CertTree := (.branch false t92221 [(3,t92222),(5,t92223),(7,t92224),(8,t92225)])
theorem t55745_ok : checkTreeNode 12 85 10 [1,8,4,0,6,0,7,0,0,2,3] [] [] t55745 = true := by
  dsimp only [t55745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92221_ok,t92222_ok,t92223_ok,t92224_ok,t92225_ok]
  decide +kernel
def t55744 : CertTree := (.dual 16 [(3,p 0x1120e60e728b14830e1882),(1,p 0xe738b14830e1882)] [])
theorem t55744_ok : checkTreeNode 12 85 10 [1,0,4,0,6,7,0,8,9,2,3] [] [] t55744 = true := by
  decide +kernel
def t55743 : CertTree := (.branch false t92217 [(1,t92218),(3,t92219),(8,t92220)])
theorem t55743_ok : checkTreeNode 12 85 10 [1,0,4,0,6,7,9,8,0,2,3] [] [] t55743 = true := by
  dsimp only [t55743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92217_ok,t92218_ok,t92219_ok,t92220_ok]
  decide +kernel
def t55742 : CertTree := (.conflictDup 2 4 4 6)
theorem t55742_ok : checkTreeNode 12 85 10 [1,0,4,9,6,7,0,8,0,2,3] [] [] t55742 = true := by
  decide +kernel
def t55741 : CertTree := (.conflictDup 1 3 4 6)
theorem t55741_ok : checkTreeNode 12 85 10 [1,9,4,0,6,7,0,8,0,2,3] [] [] t55741 = true := by
  decide +kernel
def t55740 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55740_ok : checkTreeNode 12 85 10 [1,0,4,0,6,7,0,8,0,2,3] [9] [] t55740 = true := by
  decide +kernel
def t55739 : CertTree := (.branch false t92213 [(1,t92214),(3,t92215),(7,t92216)])
theorem t55739_ok : checkTreeNode 12 85 10 [1,0,4,0,6,7,8,0,9,2,3] [] [] t55739 = true := by
  dsimp only [t55739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92213_ok,t92214_ok,t92215_ok,t92216_ok]
  decide +kernel
def t55738 : CertTree := (.branch false t92209 [(1,t92210),(3,t92211),(8,t92212)])
theorem t55738_ok : checkTreeNode 12 85 10 [1,0,4,0,6,7,8,9,0,2,3] [] [] t55738 = true := by
  dsimp only [t55738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92209_ok,t92210_ok,t92211_ok,t92212_ok]
  decide +kernel
def t55737 : CertTree := (.conflictDup 3 5 5 7)
theorem t55737_ok : checkTreeNode 12 85 10 [1,0,4,9,6,7,8,0,0,2,3] [] [] t55737 = true := by
  decide +kernel
def t55736 : CertTree := (.conflictDup 1 3 4 6)
theorem t55736_ok : checkTreeNode 12 85 10 [1,9,4,0,6,7,8,0,0,2,3] [] [] t55736 = true := by
  decide +kernel
def t55735 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t55735_ok : checkTreeNode 12 85 10 [1,0,4,0,6,7,8,0,0,2,3] [9] [] t55735 = true := by
  decide +kernel
def t55734 : CertTree := (.conflictDup 1 3 8 10)
theorem t55734_ok : checkTreeNode 12 85 10 [1,7,4,0,6,0,0,0,9,2,3] [] [] t55734 = true := by
  decide +kernel
def t55733 : CertTree := (.branch false t92204 [(3,t92205),(5,t92206),(6,t92207),(8,t92208)])
theorem t55733_ok : checkTreeNode 12 85 10 [1,7,4,0,6,0,0,9,0,2,3] [] [] t55733 = true := by
  dsimp only [t55733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92204_ok,t92205_ok,t92206_ok,t92207_ok,t92208_ok]
  decide +kernel
def t55732 : CertTree := (.branch false t92199 [(3,t92200),(5,t92201),(7,t92202),(8,t92203)])
theorem t55732_ok : checkTreeNode 12 85 10 [1,7,4,0,6,0,9,0,0,2,3] [] [] t55732 = true := by
  dsimp only [t55732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92199_ok,t92200_ok,t92201_ok,t92202_ok,t92203_ok]
  decide +kernel
def t55731 : CertTree := (.dual 2 [(1,p 0x1544739c2108),(1,p 0x44739c2108)] [])
theorem t55731_ok : checkTreeNode 12 85 10 [1,7,4,0,6,9,0,0,0,2,3] [] [] t55731 = true := by
  decide +kernel
def t55730 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t55730_ok : checkTreeNode 12 85 10 [1,7,4,9,6,0,0,0,0,2,3] [] [] t55730 = true := by
  decide +kernel
def t55729 : CertTree := (.dual 48 [(2,p 0x175d74c831478c41852082902),(1,p 0x175d344731468a41842082102),(2,p 0x175d144731468841842082102),(3,p 0x174513c63142908),(1,p 0x113c63182108)] [])
theorem t55729_ok : checkTreeNode 12 85 10 [1,7,4,0,6,0,0,0,0,2,3] [9] [] t55729 = true := by
  decide +kernel
def t29869 : CertTree := (.dual 4 [(1,p 0x2278e628b14830e1882)] [])
theorem t29869_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,0,8,7,2,3] [] [] t29869 = true := by
  decide +kernel
def t29868 : CertTree := (.advance 8 10 t55773)
theorem t29868_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,8,0,7,2,3] [] [] t29868 = true := by
  dsimp only [t29868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55773_ok]
  decide +kernel
def t29867 : CertTree := (.advance 8 10 t55772)
theorem t29867_ok : checkTreeNode 12 85 9 [1,0,4,0,6,8,0,0,7,2,3] [] [] t29867 = true := by
  dsimp only [t29867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55772_ok]
  decide +kernel
def t29866 : CertTree := (.conflictDup 2 4 8 11)
theorem t29866_ok : checkTreeNode 12 85 9 [1,0,4,8,6,0,0,0,7,2,3] [] [] t29866 = true := by
  decide +kernel
def t29865 : CertTree := (.conflictDup 1 3 8 11)
theorem t29865_ok : checkTreeNode 12 85 9 [1,8,4,0,6,0,0,0,7,2,3] [] [] t29865 = true := by
  decide +kernel
def t29864 : CertTree := (.dual 48 [(2,p 0xbae990628f1883162882),(1,p 0xba688e628d1483122082),(2,p 0xba288e628d1083122082),(3,p 0x2289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t29864_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,0,0,7,2,3] [8] [] t29864 = true := by
  decide +kernel
def t29863 : CertTree := (.dual 4 [(1,p 0x2278e628b14830e1882)] [])
theorem t29863_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,0,7,8,2,3] [] [] t29863 = true := by
  decide +kernel
def t29862 : CertTree := (.branch false t55767 [(1,t55768),(3,t55769),(5,t55770),(8,t55771)])
theorem t29862_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,8,7,0,2,3] [] [] t29862 = true := by
  dsimp only [t29862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55767_ok,t55768_ok,t55769_ok,t55770_ok,t55771_ok]
  decide +kernel
def t29861 : CertTree := (.branch false t55762 [(1,t55763),(3,t55764),(6,t55765),(8,t55766)])
theorem t29861_ok : checkTreeNode 12 85 9 [1,0,4,0,6,8,0,7,0,2,3] [] [] t29861 = true := by
  dsimp only [t29861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55762_ok,t55763_ok,t55764_ok,t55765_ok,t55766_ok]
  decide +kernel
def t29860 : CertTree := (.dual 10000 [(114,p 0xb9694174c8314398818c3162882),(454,p 0xb969417448314398818c3162882),(227,p 0xb969417447314318818c3162882),(455,p 0xb969411447314318818c3162882)] [])
theorem t29860_ok : checkTreeNode 12 85 9 [1,0,4,8,6,0,0,7,0,2,3] [] [] t29860 = true := by
  decide +kernel
def t29859 : CertTree := (.advance 0 2 t55761)
theorem t29859_ok : checkTreeNode 12 85 9 [1,8,4,0,6,0,0,7,0,2,3] [] [] t29859 = true := by
  dsimp only [t29859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55761_ok]
  decide +kernel
def t29858 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t29858_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,0,7,0,2,3] [8] [] t29858 = true := by
  decide +kernel
def t29857 : CertTree := (.branch false t55756 [(1,t55757),(3,t55758),(5,t55759),(7,t55760)])
theorem t29857_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,7,0,8,2,3] [] [] t29857 = true := by
  dsimp only [t29857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55756_ok,t55757_ok,t55758_ok,t55759_ok,t55760_ok]
  decide +kernel
def t29856 : CertTree := (.branch false t55751 [(1,t55752),(3,t55753),(5,t55754),(8,t55755)])
theorem t29856_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,7,8,0,2,3] [] [] t29856 = true := by
  dsimp only [t29856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55751_ok,t55752_ok,t55753_ok,t55754_ok,t55755_ok]
  decide +kernel
def t29855 : CertTree := (.branch false t55746 [(1,t55747),(3,t55748),(7,t55749),(8,t55750)])
theorem t29855_ok : checkTreeNode 12 85 9 [1,0,4,0,6,8,7,0,0,2,3] [] [] t29855 = true := by
  dsimp only [t29855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55746_ok,t55747_ok,t55748_ok,t55749_ok,t55750_ok]
  decide +kernel
def t29854 : CertTree := (.dual 5001 [(469,p 0xbae520e44731439881cc3162882),(156,p 0x5d729071e398a18c4162882)] [])
theorem t29854_ok : checkTreeNode 12 85 9 [1,0,4,8,6,0,7,0,0,2,3] [] [] t29854 = true := by
  decide +kernel
def t29853 : CertTree := (.advance 0 2 t55745)
theorem t29853_ok : checkTreeNode 12 85 9 [1,8,4,0,6,0,7,0,0,2,3] [] [] t29853 = true := by
  dsimp only [t29853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55745_ok]
  decide +kernel
def t29852 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t29852_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,7,0,0,2,3] [8] [] t29852 = true := by
  decide +kernel
def t29851 : CertTree := (.conflictDup 4 6 8 11)
theorem t29851_ok : checkTreeNode 12 85 9 [1,0,4,0,6,7,0,0,8,2,3] [] [] t29851 = true := by
  decide +kernel
def t29850 : CertTree := (.branch false t55740 [(1,t55741),(3,t55742),(6,t55743),(8,t55744)])
theorem t29850_ok : checkTreeNode 12 85 9 [1,0,4,0,6,7,0,8,0,2,3] [] [] t29850 = true := by
  dsimp only [t29850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55740_ok,t55741_ok,t55742_ok,t55743_ok,t55744_ok]
  decide +kernel
def t29849 : CertTree := (.branch false t55735 [(1,t55736),(3,t55737),(7,t55738),(8,t55739)])
theorem t29849_ok : checkTreeNode 12 85 9 [1,0,4,0,6,7,8,0,0,2,3] [] [] t29849 = true := by
  dsimp only [t29849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55735_ok,t55736_ok,t55737_ok,t55738_ok,t55739_ok]
  decide +kernel
def t29848 : CertTree := (.dual 10001 [(60,p 0xbae990730739439c81ce3162882),(181,p 0xbae990730739439c81ce3122082),(964,p 0x2eba641cc1ce5122082),(60,p 0x2eaa641cc1ce5122082),(181,p 0x2e9a241cc1ce5122082),(120,p 0x174511ce6122082),(121,p 0x134511ce60e1882)] [])
theorem t29848_ok : checkTreeNode 12 85 9 [1,0,4,8,6,7,0,0,0,2,3] [] [] t29848 = true := by
  decide +kernel
def t29847 : CertTree := (.conflictDup 0 3 4 6)
theorem t29847_ok : checkTreeNode 12 85 9 [1,8,4,0,6,7,0,0,0,2,3] [] [] t29847 = true := by
  decide +kernel
def t29846 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t29846_ok : checkTreeNode 12 85 9 [1,0,4,0,6,7,0,0,0,2,3] [8] [] t29846 = true := by
  decide +kernel
def t29845 : CertTree := (.branch false t55729 [(3,t55730),(5,t55731),(6,t55732),(7,t55733),(8,t55734)])
theorem t29845_ok : checkTreeNode 12 85 9 [1,7,4,0,6,0,0,0,0,2,3] [] [] t29845 = true := by
  dsimp only [t29845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55729_ok,t55730_ok,t55731_ok,t55732_ok,t55733_ok,t55734_ok]
  decide +kernel
def t15177 : CertTree := (.branch false t29864 [(1,t29865),(3,t29866),(5,t29867),(6,t29868),(7,t29869)])
theorem t15177_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,0,0,7,2,3] [] [] t15177 = true := by
  dsimp only [t15177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29864_ok,t29865_ok,t29866_ok,t29867_ok,t29868_ok,t29869_ok]
  decide +kernel
def t15176 : CertTree := (.branch false t29858 [(1,t29859),(3,t29860),(5,t29861),(6,t29862),(8,t29863)])
theorem t15176_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,0,7,0,2,3] [] [] t15176 = true := by
  dsimp only [t15176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29858_ok,t29859_ok,t29860_ok,t29861_ok,t29862_ok,t29863_ok]
  decide +kernel
def t15175 : CertTree := (.branch false t29852 [(1,t29853),(3,t29854),(5,t29855),(7,t29856),(8,t29857)])
theorem t15175_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,7,0,0,2,3] [] [] t15175 = true := by
  dsimp only [t15175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29852_ok,t29853_ok,t29854_ok,t29855_ok,t29856_ok,t29857_ok]
  decide +kernel
def t15174 : CertTree := (.branch false t29846 [(1,t29847),(3,t29848),(6,t29849),(7,t29850),(8,t29851)])
theorem t15174_ok : checkTreeNode 12 85 8 [1,0,4,0,6,7,0,0,0,2,3] [] [] t15174 = true := by
  dsimp only [t15174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29846_ok,t29847_ok,t29848_ok,t29849_ok,t29850_ok,t29851_ok]
  decide +kernel
def t15173 : CertTree := (.dual 10002 [(82,p 0x175d74c831441881cc31a3082),(246,p 0x175d74c8314398818c3162882),(82,p 0x175d5448314398818c3162882),(574,p 0x175d5447314318818c3162882),(491,p 0x5d144f18c50e1882)] [])
theorem t15173_ok : checkTreeNode 12 85 8 [1,0,4,7,6,0,0,0,0,2,3] [] [] t15173 = true := by
  decide +kernel
def t15172 : CertTree := (.advance 0 2 t29845)
theorem t15172_ok : checkTreeNode 12 85 8 [1,7,4,0,6,0,0,0,0,2,3] [] [] t15172 = true := by
  dsimp only [t15172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29845_ok]
  decide +kernel
def t15171 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t15171_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,0,0,0,2,3] [7] [] t15171 = true := by
  decide +kernel
def t7148 : CertTree := (.branch false t15171 [(1,t15172),(3,t15173),(5,t15174),(6,t15175),(7,t15176),(8,t15177)])
theorem t7148_ok : checkTreeNode 12 85 7 [1,0,4,0,6,0,0,0,0,2,3] [] [] t7148 = true := by
  dsimp only [t7148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15171_ok,t15172_ok,t15173_ok,t15174_ok,t15175_ok,t15176_ok,t15177_ok]
  decide +kernel
end Pure12L85
