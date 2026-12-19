import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205471 : CertTree := (.conflictDup 1 4 5 8)
theorem t205471_ok : checkTreeNode 12 85 15 [1,12,4,6,0,3,5,14,11,7,2] [] [] t205471 = true := by
  decide +kernel
def t205470 : CertTree := (.conflictDup 3 5 8 11)
theorem t205470_ok : checkTreeNode 12 85 15 [1,12,4,6,14,3,5,0,11,7,2] [] [] t205470 = true := by
  decide +kernel
def t205469 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t205469_ok : checkTreeNode 12 85 15 [1,12,4,6,0,3,5,0,11,7,2] [14] [] t205469 = true := by
  decide +kernel
def t205400 : CertTree := (.conflictDup 3 6 7 11)
theorem t205400_ok : checkTreeNode 12 85 15 [1,0,8,10,3,12,7,14,5,4,2] [] [] t205400 = true := by
  decide +kernel
def t205399 : CertTree := (.conflictDup 1 3 4 7)
theorem t205399_ok : checkTreeNode 12 85 15 [1,14,8,10,3,12,7,0,5,4,2] [] [] t205399 = true := by
  decide +kernel
def t205398 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t205398_ok : checkTreeNode 12 85 15 [1,0,8,10,3,12,7,0,5,4,2] [14] [] t205398 = true := by
  decide +kernel
def t195127 : CertTree := (.branch false t205469 [(4,t205470),(7,t205471)])
theorem t195127_ok : checkTreeNode 12 85 14 [1,12,4,6,0,3,5,0,11,7,2] [] [] t195127 = true := by
  dsimp only [t195127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205469_ok,t205470_ok,t205471_ok]
  decide +kernel
def t195126 : CertTree := (.conflictDup 4 7 8 11)
theorem t195126_ok : checkTreeNode 12 85 14 [1,10,4,0,5,3,13,6,12,7,2] [] [] t195126 = true := by
  decide +kernel
def t195125 : CertTree := (.conflictDup 3 6 8 11)
theorem t195125_ok : checkTreeNode 12 85 14 [1,10,4,13,5,3,0,6,12,7,2] [] [] t195125 = true := by
  decide +kernel
def t195124 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t195124_ok : checkTreeNode 12 85 14 [1,10,4,0,5,3,0,6,12,7,2] [13] [] t195124 = true := by
  decide +kernel
def t194906 : CertTree := (.branch false t205398 [(1,t205399),(7,t205400)])
theorem t194906_ok : checkTreeNode 12 85 14 [1,0,8,10,3,12,7,0,5,4,2] [] [] t194906 = true := by
  dsimp only [t194906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205398_ok,t205399_ok,t205400_ok]
  decide +kernel
def t174005 : CertTree := (.conflictDup 5 8 8 11)
theorem t174005_ok : checkTreeNode 12 85 13 [1,0,4,6,0,3,5,12,11,7,2] [] [] t174005 = true := by
  decide +kernel
def t174004 : CertTree := (.conflictDup 4 7 8 11)
theorem t174004_ok : checkTreeNode 12 85 13 [1,0,4,6,12,3,5,0,11,7,2] [] [] t174004 = true := by
  decide +kernel
def t174003 : CertTree := (.advance 0 2 t195127)
theorem t174003_ok : checkTreeNode 12 85 13 [1,12,4,6,0,3,5,0,11,7,2] [] [] t174003 = true := by
  dsimp only [t174003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195127_ok]
  decide +kernel
def t174002 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t174002_ok : checkTreeNode 12 85 13 [1,0,4,6,0,3,5,0,11,7,2] [12] [] t174002 = true := by
  decide +kernel
def t174001 : CertTree := (.branch false t195124 [(3,t195125),(6,t195126)])
theorem t174001_ok : checkTreeNode 12 85 13 [1,10,4,0,5,3,0,6,12,7,2] [] [] t174001 = true := by
  dsimp only [t174001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195124_ok,t195125_ok,t195126_ok]
  decide +kernel
def t174000 : CertTree := (.conflictDup 0 3 5 7)
theorem t174000_ok : checkTreeNode 12 85 13 [1,10,4,0,5,3,12,6,0,7,2] [] [] t174000 = true := by
  decide +kernel
def t173999 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t173999_ok : checkTreeNode 12 85 13 [1,10,4,12,5,3,0,6,0,7,2] [] [] t173999 = true := by
  decide +kernel
def t173998 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173998_ok : checkTreeNode 12 85 13 [1,10,4,0,5,3,0,6,0,7,2] [12] [] t173998 = true := by
  decide +kernel
def t173997 : CertTree := (.conflictDup 6 8 8 11)
theorem t173997_ok : checkTreeNode 12 85 13 [1,0,4,5,0,3,7,12,11,6,2] [] [] t173997 = true := by
  decide +kernel
def t173996 : CertTree := (.conflictDup 3 5 8 10)
theorem t173996_ok : checkTreeNode 12 85 13 [1,0,4,5,12,3,7,0,11,6,2] [] [] t173996 = true := by
  decide +kernel
def t173995 : CertTree := (.conflictDup 0 3 8 10)
theorem t173995_ok : checkTreeNode 12 85 13 [1,12,4,5,0,3,7,0,11,6,2] [] [] t173995 = true := by
  decide +kernel
def t173994 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t173994_ok : checkTreeNode 12 85 13 [1,0,4,5,0,3,7,0,11,6,2] [12] [] t173994 = true := by
  decide +kernel
def t173993 : CertTree := (.conflictDup 6 8 8 10)
theorem t173993_ok : checkTreeNode 12 85 13 [1,0,4,5,0,3,7,11,12,6,2] [] [] t173993 = true := by
  decide +kernel
def t173992 : CertTree := (.conflictDup 2 5 5 8)
theorem t173992_ok : checkTreeNode 12 85 13 [1,0,4,5,12,3,7,11,0,6,2] [] [] t173992 = true := by
  decide +kernel
def t173991 : CertTree := (.conflictDup 1 4 5 8)
theorem t173991_ok : checkTreeNode 12 85 13 [1,12,4,5,0,3,7,11,0,6,2] [] [] t173991 = true := by
  decide +kernel
def t173990 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t173990_ok : checkTreeNode 12 85 13 [1,0,4,5,0,3,7,11,0,6,2] [12] [] t173990 = true := by
  decide +kernel
def t173989 : CertTree := (.conflictDup 4 6 9 11)
theorem t173989_ok : checkTreeNode 12 85 13 [1,5,4,0,11,3,0,8,7,12,2] [] [] t173989 = true := by
  decide +kernel
def t173988 : CertTree := (.conflictDup 5 7 7 9)
theorem t173988_ok : checkTreeNode 12 85 13 [1,5,4,0,11,3,12,8,7,0,2] [] [] t173988 = true := by
  decide +kernel
def t173987 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t173987_ok : checkTreeNode 12 85 13 [1,5,4,12,11,3,0,8,7,0,2] [] [] t173987 = true := by
  decide +kernel
def t173986 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t173986_ok : checkTreeNode 12 85 13 [1,5,4,0,11,3,0,8,7,0,2] [12] [] t173986 = true := by
  decide +kernel
def t173985 : CertTree := (.conflictDup 4 6 9 11)
theorem t173985_ok : checkTreeNode 12 85 13 [1,5,4,0,11,3,0,7,8,12,2] [] [] t173985 = true := by
  decide +kernel
def t173984 : CertTree := (.conflictDup 5 7 7 9)
theorem t173984_ok : checkTreeNode 12 85 13 [1,5,4,0,11,3,12,7,8,0,2] [] [] t173984 = true := by
  decide +kernel
def t173983 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t173983_ok : checkTreeNode 12 85 13 [1,5,4,12,11,3,0,7,8,0,2] [] [] t173983 = true := by
  decide +kernel
def t173982 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t173982_ok : checkTreeNode 12 85 13 [1,5,4,0,11,3,0,7,8,0,2] [12] [] t173982 = true := by
  decide +kernel
def t173625 : CertTree := (.conflictDup 5 7 7 9)
theorem t173625_ok : checkTreeNode 12 85 13 [1,0,8,0,3,10,7,12,5,4,2] [] [] t173625 = true := by
  decide +kernel
def t173624 : CertTree := (.conflictDup 2 4 4 7)
theorem t173624_ok : checkTreeNode 12 85 13 [1,0,8,12,3,10,7,0,5,4,2] [] [] t173624 = true := by
  decide +kernel
def t173623 : CertTree := (.conflictDup 1 3 4 7)
theorem t173623_ok : checkTreeNode 12 85 13 [1,12,8,0,3,10,7,0,5,4,2] [] [] t173623 = true := by
  decide +kernel
def t173622 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t173622_ok : checkTreeNode 12 85 13 [1,0,8,0,3,10,7,0,5,4,2] [12] [] t173622 = true := by
  decide +kernel
def t173621 : CertTree := (.conflictDup 2 5 7 10)
theorem t173621_ok : checkTreeNode 12 85 13 [1,0,8,10,3,0,7,12,5,4,2] [] [] t173621 = true := by
  decide +kernel
def t173620 : CertTree := (.advance 3 5 t194906)
theorem t173620_ok : checkTreeNode 12 85 13 [1,0,8,10,3,12,7,0,5,4,2] [] [] t173620 = true := by
  dsimp only [t173620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194906_ok]
  decide +kernel
def t173619 : CertTree := (.conflictDup 0 2 3 5)
theorem t173619_ok : checkTreeNode 12 85 13 [1,12,8,10,3,0,7,0,5,4,2] [] [] t173619 = true := by
  decide +kernel
def t173618 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t173618_ok : checkTreeNode 12 85 13 [1,0,8,10,3,0,7,0,5,4,2] [12] [] t173618 = true := by
  decide +kernel
def t173617 : CertTree := (.conflictDup 4 7 7 10)
theorem t173617_ok : checkTreeNode 12 85 13 [1,0,7,0,3,10,8,12,5,4,2] [] [] t173617 = true := by
  decide +kernel
def t173616 : CertTree := (.dual 4 [(1,p 0x1521070e1882)] [])
theorem t173616_ok : checkTreeNode 12 85 13 [1,0,7,12,3,10,8,0,5,4,2] [] [] t173616 = true := by
  decide +kernel
def t173615 : CertTree := (.conflictDup 0 2 4 6)
theorem t173615_ok : checkTreeNode 12 85 13 [1,12,7,0,3,10,8,0,5,4,2] [] [] t173615 = true := by
  decide +kernel
def t173614 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t173614_ok : checkTreeNode 12 85 13 [1,0,7,0,3,10,8,0,5,4,2] [12] [] t173614 = true := by
  decide +kernel
def t173613 : CertTree := (.conflictDup 2 4 7 9)
theorem t173613_ok : checkTreeNode 12 85 13 [1,0,7,10,3,0,8,12,5,4,2] [] [] t173613 = true := by
  decide +kernel
def t173612 : CertTree := (.conflictDup 2 5 5 7)
theorem t173612_ok : checkTreeNode 12 85 13 [1,0,7,10,3,12,8,0,5,4,2] [] [] t173612 = true := by
  decide +kernel
def t173611 : CertTree := (.conflictDup 0 2 3 5)
theorem t173611_ok : checkTreeNode 12 85 13 [1,12,7,10,3,0,8,0,5,4,2] [] [] t173611 = true := by
  decide +kernel
def t173610 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t173610_ok : checkTreeNode 12 85 13 [1,0,7,10,3,0,8,0,5,4,2] [12] [] t173610 = true := by
  decide +kernel
def t139962 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t139962_ok : checkTreeNode 12 85 12 [1,0,4,10,0,3,5,11,6,7,2] [] [] t139962 = true := by
  decide +kernel
def t139961 : CertTree := (.conflictDup 2 4 4 6)
theorem t139961_ok : checkTreeNode 12 85 12 [1,0,4,10,11,3,5,0,6,7,2] [] [] t139961 = true := by
  decide +kernel
def t139960 : CertTree := (.conflictDup 1 3 8 11)
theorem t139960_ok : checkTreeNode 12 85 12 [1,11,4,10,0,3,5,0,6,7,2] [] [] t139960 = true := by
  decide +kernel
def t139959 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t139959_ok : checkTreeNode 12 85 12 [1,0,4,10,0,3,5,0,6,7,2] [11] [] t139959 = true := by
  decide +kernel
def t139958 : CertTree := (.branch false t174002 [(1,t174003),(4,t174004),(7,t174005)])
theorem t139958_ok : checkTreeNode 12 85 12 [1,0,4,6,0,3,5,0,11,7,2] [] [] t139958 = true := by
  dsimp only [t139958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174002_ok,t174003_ok,t174004_ok,t174005_ok]
  decide +kernel
def t139957 : CertTree := (.dual 9996 [(526,p 0x5cb4a05a4e2d262241481ca31a3082),(263,p 0x5cb4a04a4e25261e394818a3122082),(1579,p 0x25290a1082)] [])
theorem t139957_ok : checkTreeNode 12 85 12 [1,0,4,6,0,3,5,11,0,7,2] [] [] t139957 = true := by
  decide +kernel
def t139956 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t139956_ok : checkTreeNode 12 85 12 [1,0,4,6,11,3,5,0,0,7,2] [] [] t139956 = true := by
  decide +kernel
def t139955 : CertTree := (.dual 10002 [(1667,p 0x174c841c420c3c62902946),(3333,p 0x264210)] [])
theorem t139955_ok : checkTreeNode 12 85 12 [1,11,4,6,0,3,5,0,0,7,2] [] [] t139955 = true := by
  decide +kernel
def t139954 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t139954_ok : checkTreeNode 12 85 12 [1,0,4,6,0,3,5,0,0,7,2] [11] [] t139954 = true := by
  decide +kernel
def t139953 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t139953_ok : checkTreeNode 12 85 12 [1,0,4,0,5,3,11,10,6,7,2] [] [] t139953 = true := by
  decide +kernel
def t139952 : CertTree := (.conflictDup 2 4 8 11)
theorem t139952_ok : checkTreeNode 12 85 12 [1,0,4,11,5,3,0,10,6,7,2] [] [] t139952 = true := by
  decide +kernel
def t139951 : CertTree := (.conflictDup 1 3 8 11)
theorem t139951_ok : checkTreeNode 12 85 12 [1,11,4,0,5,3,0,10,6,7,2] [] [] t139951 = true := by
  decide +kernel
def t139950 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t139950_ok : checkTreeNode 12 85 12 [1,0,4,0,5,3,0,10,6,7,2] [11] [] t139950 = true := by
  decide +kernel
def t139949 : CertTree := (.conflictDup 4 7 8 11)
theorem t139949_ok : checkTreeNode 12 85 12 [1,0,4,0,5,3,11,6,10,7,2] [] [] t139949 = true := by
  decide +kernel
def t139948 : CertTree := (.conflictDup 3 6 8 11)
theorem t139948_ok : checkTreeNode 12 85 12 [1,0,4,11,5,3,0,6,10,7,2] [] [] t139948 = true := by
  decide +kernel
def t139947 : CertTree := (.conflictDup 0 3 7 9)
theorem t139947_ok : checkTreeNode 12 85 12 [1,11,4,0,5,3,0,6,10,7,2] [] [] t139947 = true := by
  decide +kernel
def t139946 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t139946_ok : checkTreeNode 12 85 12 [1,0,4,0,5,3,0,6,10,7,2] [11] [] t139946 = true := by
  decide +kernel
def t139945 : CertTree := (.branch false t173998 [(3,t173999),(6,t174000),(8,t174001)])
theorem t139945_ok : checkTreeNode 12 85 12 [1,10,4,0,5,3,0,6,0,7,2] [] [] t139945 = true := by
  dsimp only [t139945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173998_ok,t173999_ok,t174000_ok,t174001_ok]
  decide +kernel
def t139944 : CertTree := (.branch false t173994 [(1,t173995),(4,t173996),(7,t173997)])
theorem t139944_ok : checkTreeNode 12 85 12 [1,0,4,5,0,3,7,0,11,6,2] [] [] t139944 = true := by
  dsimp only [t139944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173994_ok,t173995_ok,t173996_ok,t173997_ok]
  decide +kernel
def t139943 : CertTree := (.branch false t173990 [(1,t173991),(4,t173992),(8,t173993)])
theorem t139943_ok : checkTreeNode 12 85 12 [1,0,4,5,0,3,7,11,0,6,2] [] [] t139943 = true := by
  dsimp only [t139943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173990_ok,t173991_ok,t173992_ok,t173993_ok]
  decide +kernel
def t139942 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t139942_ok : checkTreeNode 12 85 12 [1,0,4,5,11,3,7,0,0,6,2] [] [] t139942 = true := by
  decide +kernel
def t139941 : CertTree := (.dual 10003 [(1429,p 0x174c841c420c3c62903146),(4285,p 0x264210)] [])
theorem t139941_ok : checkTreeNode 12 85 12 [1,11,4,5,0,3,7,0,0,6,2] [] [] t139941 = true := by
  decide +kernel
def t139940 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t139940_ok : checkTreeNode 12 85 12 [1,0,4,5,0,3,7,0,0,6,2] [11] [] t139940 = true := by
  decide +kernel
def t139939 : CertTree := (.dual 2 [(1,p 0x3c73986922106)] [])
theorem t139939_ok : checkTreeNode 12 85 12 [1,5,4,0,0,3,0,8,7,11,2] [] [] t139939 = true := by
  decide +kernel
def t139938 : CertTree := (.dual 2 [(1,p 0xb5286922106)] [])
theorem t139938_ok : checkTreeNode 12 85 12 [1,5,4,0,0,3,11,8,7,0,2] [] [] t139938 = true := by
  decide +kernel
def t139937 : CertTree := (.branch false t173986 [(3,t173987),(6,t173988),(9,t173989)])
theorem t139937_ok : checkTreeNode 12 85 12 [1,5,4,0,11,3,0,8,7,0,2] [] [] t139937 = true := by
  dsimp only [t139937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173986_ok,t173987_ok,t173988_ok,t173989_ok]
  decide +kernel
def t139936 : CertTree := (.conflictDup 2 4 7 9)
theorem t139936_ok : checkTreeNode 12 85 12 [1,5,4,11,0,3,0,8,7,0,2] [] [] t139936 = true := by
  decide +kernel
def t139935 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t139935_ok : checkTreeNode 12 85 12 [1,5,4,0,0,3,0,8,7,0,2] [11] [] t139935 = true := by
  decide +kernel
def t139934 : CertTree := (.dual 2 [(1,p 0x3c73986922106)] [])
theorem t139934_ok : checkTreeNode 12 85 12 [1,5,4,0,0,3,0,7,8,11,2] [] [] t139934 = true := by
  decide +kernel
def t139933 : CertTree := (.dual 2 [(1,p 0xb5286922106)] [])
theorem t139933_ok : checkTreeNode 12 85 12 [1,5,4,0,0,3,11,7,8,0,2] [] [] t139933 = true := by
  decide +kernel
def t139932 : CertTree := (.branch false t173982 [(3,t173983),(6,t173984),(9,t173985)])
theorem t139932_ok : checkTreeNode 12 85 12 [1,5,4,0,11,3,0,7,8,0,2] [] [] t139932 = true := by
  dsimp only [t139932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173982_ok,t173983_ok,t173984_ok,t173985_ok]
  decide +kernel
def t139931 : CertTree := (.conflictDup 2 4 7 9)
theorem t139931_ok : checkTreeNode 12 85 12 [1,5,4,11,0,3,0,7,8,0,2] [] [] t139931 = true := by
  decide +kernel
def t139930 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t139930_ok : checkTreeNode 12 85 12 [1,5,4,0,0,3,0,7,8,0,2] [11] [] t139930 = true := by
  decide +kernel
def t139480 : CertTree := (.branch false t173622 [(1,t173623),(3,t173624),(7,t173625)])
theorem t139480_ok : checkTreeNode 12 85 12 [1,0,8,0,3,10,7,0,5,4,2] [] [] t139480 = true := by
  dsimp only [t139480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173622_ok,t173623_ok,t173624_ok,t173625_ok]
  decide +kernel
def t139479 : CertTree := (.branch false t173618 [(1,t173619),(5,t173620),(7,t173621)])
theorem t139479_ok : checkTreeNode 12 85 12 [1,0,8,10,3,0,7,0,5,4,2] [] [] t139479 = true := by
  dsimp only [t139479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173618_ok,t173619_ok,t173620_ok,t173621_ok]
  decide +kernel
def t139478 : CertTree := (.branch false t173614 [(1,t173615),(3,t173616),(7,t173617)])
theorem t139478_ok : checkTreeNode 12 85 12 [1,0,7,0,3,10,8,0,5,4,2] [] [] t139478 = true := by
  dsimp only [t139478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173614_ok,t173615_ok,t173616_ok,t173617_ok]
  decide +kernel
def t139477 : CertTree := (.branch false t173610 [(1,t173611),(5,t173612),(7,t173613)])
theorem t139477_ok : checkTreeNode 12 85 12 [1,0,7,10,3,0,8,0,5,4,2] [] [] t139477 = true := by
  dsimp only [t139477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173610_ok,t173611_ok,t173612_ok,t173613_ok]
  decide +kernel
def t101096 : CertTree := (.conflictDup 6 8 8 11)
theorem t101096_ok : checkTreeNode 12 85 11 [1,0,4,0,0,3,5,10,6,7,2] [] [] t101096 = true := by
  decide +kernel
def t101095 : CertTree := (.conflictDup 4 6 8 10)
theorem t101095_ok : checkTreeNode 12 85 11 [1,0,4,0,10,3,5,0,6,7,2] [] [] t101095 = true := by
  decide +kernel
def t101094 : CertTree := (.branch false t139959 [(1,t139960),(4,t139961),(7,t139962)])
theorem t101094_ok : checkTreeNode 12 85 11 [1,0,4,10,0,3,5,0,6,7,2] [] [] t101094 = true := by
  dsimp only [t101094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139959_ok,t139960_ok,t139961_ok,t139962_ok]
  decide +kernel
def t101093 : CertTree := (.conflictDup 0 3 8 11)
theorem t101093_ok : checkTreeNode 12 85 11 [1,10,4,0,0,3,5,0,6,7,2] [] [] t101093 = true := by
  decide +kernel
def t101092 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t101092_ok : checkTreeNode 12 85 11 [1,0,4,0,0,3,5,0,6,7,2] [10] [] t101092 = true := by
  decide +kernel
def t101091 : CertTree := (.branch false t139954 [(1,t139955),(4,t139956),(7,t139957),(8,t139958)])
theorem t101091_ok : checkTreeNode 12 85 11 [1,0,4,6,0,3,5,0,0,7,2] [] [] t101091 = true := by
  dsimp only [t101091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139954_ok,t139955_ok,t139956_ok,t139957_ok,t139958_ok]
  decide +kernel
def t101090 : CertTree := (.branch false t139950 [(1,t139951),(3,t139952),(6,t139953)])
theorem t101090_ok : checkTreeNode 12 85 11 [1,0,4,0,5,3,0,10,6,7,2] [] [] t101090 = true := by
  dsimp only [t101090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139950_ok,t139951_ok,t139952_ok,t139953_ok]
  decide +kernel
def t101089 : CertTree := (.conflictDup 5 7 8 10)
theorem t101089_ok : checkTreeNode 12 85 11 [1,0,4,0,5,3,10,0,6,7,2] [] [] t101089 = true := by
  decide +kernel
def t101088 : CertTree := (.conflictDup 3 5 8 11)
theorem t101088_ok : checkTreeNode 12 85 11 [1,0,4,10,5,3,0,0,6,7,2] [] [] t101088 = true := by
  decide +kernel
def t101087 : CertTree := (.conflictDup 0 3 8 11)
theorem t101087_ok : checkTreeNode 12 85 11 [1,10,4,0,5,3,0,0,6,7,2] [] [] t101087 = true := by
  decide +kernel
def t101086 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t101086_ok : checkTreeNode 12 85 11 [1,0,4,0,5,3,0,0,6,7,2] [10] [] t101086 = true := by
  decide +kernel
def t101085 : CertTree := (.conflictDup 6 8 8 11)
theorem t101085_ok : checkTreeNode 12 85 11 [1,0,4,0,5,3,10,7,6,9,2] [] [] t101085 = true := by
  decide +kernel
def t101084 : CertTree := (.conflictDup 3 5 8 10)
theorem t101084_ok : checkTreeNode 12 85 11 [1,0,4,10,5,3,0,7,6,9,2] [] [] t101084 = true := by
  decide +kernel
def t101083 : CertTree := (.conflictDup 0 2 9 11)
theorem t101083_ok : checkTreeNode 12 85 11 [1,10,4,0,5,3,0,7,6,9,2] [] [] t101083 = true := by
  decide +kernel
def t101082 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t101082_ok : checkTreeNode 12 85 11 [1,0,4,0,5,3,0,7,6,9,2] [10] [] t101082 = true := by
  decide +kernel
def t101081 : CertTree := (.branch false t139946 [(1,t139947),(3,t139948),(6,t139949)])
theorem t101081_ok : checkTreeNode 12 85 11 [1,0,4,0,5,3,0,6,10,7,2] [] [] t101081 = true := by
  dsimp only [t101081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139946_ok,t139947_ok,t139948_ok,t139949_ok]
  decide +kernel
def t101080 : CertTree := (.dual 10004 [(455,p 0x5cb4a05a4e2d2616929120831a3082),(454,p 0x172d2812938d18830e1882)] [])
theorem t101080_ok : checkTreeNode 12 85 11 [1,0,4,0,5,3,10,6,0,7,2] [] [] t101080 = true := by
  decide +kernel
def t101079 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t101079_ok : checkTreeNode 12 85 11 [1,0,4,10,5,3,0,6,0,7,2] [] [] t101079 = true := by
  decide +kernel
def t101078 : CertTree := (.advance 0 2 t139945)
theorem t101078_ok : checkTreeNode 12 85 11 [1,10,4,0,5,3,0,6,0,7,2] [] [] t101078 = true := by
  dsimp only [t101078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139945_ok]
  decide +kernel
def t101077 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t101077_ok : checkTreeNode 12 85 11 [1,0,4,0,5,3,0,6,0,7,2] [10] [] t101077 = true := by
  decide +kernel
def t101076 : CertTree := (.conflictDup 4 7 8 11)
theorem t101076_ok : checkTreeNode 12 85 11 [1,0,4,0,5,3,10,6,7,9,2] [] [] t101076 = true := by
  decide +kernel
def t101075 : CertTree := (.conflictDup 3 6 8 11)
theorem t101075_ok : checkTreeNode 12 85 11 [1,0,4,10,5,3,0,6,7,9,2] [] [] t101075 = true := by
  decide +kernel
def t101074 : CertTree := (.conflictDup 0 2 9 11)
theorem t101074_ok : checkTreeNode 12 85 11 [1,10,4,0,5,3,0,6,7,9,2] [] [] t101074 = true := by
  decide +kernel
def t101073 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t101073_ok : checkTreeNode 12 85 11 [1,0,4,0,5,3,0,6,7,9,2] [10] [] t101073 = true := by
  decide +kernel
def t101072 : CertTree := (.branch false t139940 [(1,t139941),(4,t139942),(7,t139943),(8,t139944)])
theorem t101072_ok : checkTreeNode 12 85 11 [1,0,4,5,0,3,7,0,0,6,2] [] [] t101072 = true := by
  dsimp only [t101072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139940_ok,t139941_ok,t139942_ok,t139943_ok,t139944_ok]
  decide +kernel
def t101071 : CertTree := (.branch false t139935 [(3,t139936),(4,t139937),(6,t139938),(9,t139939)])
theorem t101071_ok : checkTreeNode 12 85 11 [1,5,4,0,0,3,0,8,7,0,2] [] [] t101071 = true := by
  dsimp only [t101071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139935_ok,t139936_ok,t139937_ok,t139938_ok,t139939_ok]
  decide +kernel
def t101070 : CertTree := (.branch false t139930 [(3,t139931),(4,t139932),(6,t139933),(9,t139934)])
theorem t101070_ok : checkTreeNode 12 85 11 [1,5,4,0,0,3,0,7,8,0,2] [] [] t101070 = true := by
  dsimp only [t101070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139930_ok,t139931_ok,t139932_ok,t139933_ok,t139934_ok]
  decide +kernel
def t100743 : CertTree := (.dual 10000 [(234,p 0xb8e628f1883122082),(351,p 0x78e628d1483122082),(351,p 0x78e628d14830e1882),(204,p 0x78e628d10830e1882),(410,p 0x78c628b10830e1882),(146,p 0x78c628b10830a1082),(29,p 0x1e318a14840a1082),(1140,p 0x318c10840a1082)] [])
theorem t100743_ok : checkTreeNode 12 85 11 [1,0,8,0,3,0,7,10,5,4,2] [] [] t100743 = true := by
  decide +kernel
def t100742 : CertTree := (.advance 8 11 t139480)
theorem t100742_ok : checkTreeNode 12 85 11 [1,0,8,0,3,10,7,0,5,4,2] [] [] t100742 = true := by
  dsimp only [t100742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139480_ok]
  decide +kernel
def t100741 : CertTree := (.advance 8 11 t139479)
theorem t100741_ok : checkTreeNode 12 85 11 [1,0,8,10,3,0,7,0,5,4,2] [] [] t100741 = true := by
  dsimp only [t100741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139479_ok]
  decide +kernel
def t100740 : CertTree := (.conflictDup 0 2 8 11)
theorem t100740_ok : checkTreeNode 12 85 11 [1,10,8,0,3,0,7,0,5,4,2] [] [] t100740 = true := by
  decide +kernel
def t100739 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t100739_ok : checkTreeNode 12 85 11 [1,0,8,0,3,0,7,0,5,4,2] [10] [] t100739 = true := by
  decide +kernel
def t100738 : CertTree := (.dual 10003 [(357,p 0x990628d1483122082),(1072,p 0x88e628d1483122082),(357,p 0xd18c50a1082),(357,p 0xa1082)] [])
theorem t100738_ok : checkTreeNode 12 85 11 [1,0,7,0,3,0,8,10,5,4,2] [] [] t100738 = true := by
  decide +kernel
def t100737 : CertTree := (.advance 8 11 t139478)
theorem t100737_ok : checkTreeNode 12 85 11 [1,0,7,0,3,10,8,0,5,4,2] [] [] t100737 = true := by
  dsimp only [t100737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139478_ok]
  decide +kernel
def t100736 : CertTree := (.advance 8 11 t139477)
theorem t100736_ok : checkTreeNode 12 85 11 [1,0,7,10,3,0,8,0,5,4,2] [] [] t100736 = true := by
  dsimp only [t100736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139477_ok]
  decide +kernel
def t100735 : CertTree := (.conflictDup 0 2 8 11)
theorem t100735_ok : checkTreeNode 12 85 11 [1,10,7,0,3,0,8,0,5,4,2] [] [] t100735 = true := by
  decide +kernel
def t100734 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t100734_ok : checkTreeNode 12 85 11 [1,0,7,0,3,0,8,0,5,4,2] [10] [] t100734 = true := by
  decide +kernel
def t63126 : CertTree := (.branch false t101092 [(1,t101093),(3,t101094),(4,t101095),(7,t101096)])
theorem t63126_ok : checkTreeNode 12 85 10 [1,0,4,0,0,3,5,0,6,7,2] [] [] t63126 = true := by
  dsimp only [t63126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101092_ok,t101093_ok,t101094_ok,t101095_ok,t101096_ok]
  decide +kernel
def t63125 : CertTree := (.advance 2 4 t101091)
theorem t63125_ok : checkTreeNode 12 85 10 [1,0,4,6,0,3,5,0,0,7,2] [] [] t63125 = true := by
  dsimp only [t63125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101091_ok]
  decide +kernel
def t63124 : CertTree := (.branch false t101086 [(1,t101087),(3,t101088),(6,t101089),(7,t101090)])
theorem t63124_ok : checkTreeNode 12 85 10 [1,0,4,0,5,3,0,0,6,7,2] [] [] t63124 = true := by
  dsimp only [t63124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101086_ok,t101087_ok,t101088_ok,t101089_ok,t101090_ok]
  decide +kernel
def t63123 : CertTree := (.branch false t101082 [(1,t101083),(3,t101084),(6,t101085)])
theorem t63123_ok : checkTreeNode 12 85 10 [1,0,4,0,5,3,0,7,6,9,2] [] [] t63123 = true := by
  dsimp only [t63123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101082_ok,t101083_ok,t101084_ok,t101085_ok]
  decide +kernel
def t63122 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f1883162882),(1,p 0x172d4916a40d1483122082),(2,p 0x172d4916a40d1083122082),(3,p 0x2e5a9214840e1882),(1,p 0x5a9410840a1082)] [])
theorem t63122_ok : checkTreeNode 12 85 10 [1,0,4,0,5,3,9,7,6,0,2] [] [] t63122 = true := by
  decide +kernel
def t63121 : CertTree := (.conflictDup 2 4 7 9)
theorem t63121_ok : checkTreeNode 12 85 10 [1,0,4,9,5,3,0,7,6,0,2] [] [] t63121 = true := by
  decide +kernel
def t63120 : CertTree := (.conflictDup 1 3 7 9)
theorem t63120_ok : checkTreeNode 12 85 10 [1,9,4,0,5,3,0,7,6,0,2] [] [] t63120 = true := by
  decide +kernel
def t63119 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t63119_ok : checkTreeNode 12 85 10 [1,0,4,0,5,3,0,7,6,0,2] [9] [] t63119 = true := by
  decide +kernel
def t63118 : CertTree := (.branch false t101077 [(1,t101078),(3,t101079),(6,t101080),(8,t101081)])
theorem t63118_ok : checkTreeNode 12 85 10 [1,0,4,0,5,3,0,6,0,7,2] [] [] t63118 = true := by
  dsimp only [t63118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101077_ok,t101078_ok,t101079_ok,t101080_ok,t101081_ok]
  decide +kernel
def t63117 : CertTree := (.branch false t101073 [(1,t101074),(3,t101075),(6,t101076)])
theorem t63117_ok : checkTreeNode 12 85 10 [1,0,4,0,5,3,0,6,7,9,2] [] [] t63117 = true := by
  dsimp only [t63117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101073_ok,t101074_ok,t101075_ok,t101076_ok]
  decide +kernel
def t63116 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f1883162882),(1,p 0x172d4916a40d1483122082),(2,p 0x172d4916a40d1083122082),(3,p 0x2e5a9214840e1882),(1,p 0x5a9410840a1082)] [])
theorem t63116_ok : checkTreeNode 12 85 10 [1,0,4,0,5,3,9,6,7,0,2] [] [] t63116 = true := by
  decide +kernel
def t63115 : CertTree := (.conflictDup 2 4 7 9)
theorem t63115_ok : checkTreeNode 12 85 10 [1,0,4,9,5,3,0,6,7,0,2] [] [] t63115 = true := by
  decide +kernel
def t63114 : CertTree := (.conflictDup 1 3 7 9)
theorem t63114_ok : checkTreeNode 12 85 10 [1,9,4,0,5,3,0,6,7,0,2] [] [] t63114 = true := by
  decide +kernel
def t63113 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t63113_ok : checkTreeNode 12 85 10 [1,0,4,0,5,3,0,6,7,0,2] [9] [] t63113 = true := by
  decide +kernel
def t63112 : CertTree := (.advance 5 7 t101072)
theorem t63112_ok : checkTreeNode 12 85 10 [1,0,4,5,0,3,7,0,0,6,2] [] [] t63112 = true := by
  dsimp only [t63112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101072_ok]
  decide +kernel
def t63111 : CertTree := (.advance 0 3 t101071)
theorem t63111_ok : checkTreeNode 12 85 10 [1,5,4,0,0,3,0,8,7,0,2] [] [] t63111 = true := by
  dsimp only [t63111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101071_ok]
  decide +kernel
def t63110 : CertTree := (.advance 0 3 t101070)
theorem t63110_ok : checkTreeNode 12 85 10 [1,5,4,0,0,3,0,7,8,0,2] [] [] t63110 = true := by
  dsimp only [t63110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101070_ok]
  decide +kernel
def t62828 : CertTree := (.branch false t100739 [(1,t100740),(3,t100741),(5,t100742),(7,t100743)])
theorem t62828_ok : checkTreeNode 12 85 10 [1,0,8,0,3,0,7,0,5,4,2] [] [] t62828 = true := by
  dsimp only [t62828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100739_ok,t100740_ok,t100741_ok,t100742_ok,t100743_ok]
  decide +kernel
def t62827 : CertTree := (.branch false t100734 [(1,t100735),(3,t100736),(5,t100737),(7,t100738)])
theorem t62827_ok : checkTreeNode 12 85 10 [1,0,7,0,3,0,8,0,5,4,2] [] [] t62827 = true := by
  dsimp only [t62827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100734_ok,t100735_ok,t100736_ok,t100737_ok,t100738_ok]
  decide +kernel
def t33683 : CertTree := (.advance 9 11 t63126)
theorem t33683_ok : checkTreeNode 12 85 9 [1,0,4,0,0,3,5,0,6,7,2] [] [] t33683 = true := by
  dsimp only [t33683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63126_ok]
  decide +kernel
def t33682 : CertTree := (.advance 9 11 t63125)
theorem t33682_ok : checkTreeNode 12 85 9 [1,0,4,6,0,3,5,0,0,7,2] [] [] t33682 = true := by
  dsimp only [t33682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63125_ok]
  decide +kernel
def t33681 : CertTree := (.advance 9 11 t63124)
theorem t33681_ok : checkTreeNode 12 85 9 [1,0,4,0,5,3,0,0,6,7,2] [] [] t33681 = true := by
  dsimp only [t33681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63124_ok]
  decide +kernel
def t33680 : CertTree := (.branch false t63119 [(1,t63120),(3,t63121),(6,t63122),(9,t63123)])
theorem t33680_ok : checkTreeNode 12 85 9 [1,0,4,0,5,3,0,7,6,0,2] [] [] t33680 = true := by
  dsimp only [t33680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63119_ok,t63120_ok,t63121_ok,t63122_ok,t63123_ok]
  decide +kernel
def t33679 : CertTree := (.advance 9 11 t63118)
theorem t33679_ok : checkTreeNode 12 85 9 [1,0,4,0,5,3,0,6,0,7,2] [] [] t33679 = true := by
  dsimp only [t33679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63118_ok]
  decide +kernel
def t33678 : CertTree := (.branch false t63113 [(1,t63114),(3,t63115),(6,t63116),(9,t63117)])
theorem t33678_ok : checkTreeNode 12 85 9 [1,0,4,0,5,3,0,6,7,0,2] [] [] t33678 = true := by
  dsimp only [t33678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63113_ok,t63114_ok,t63115_ok,t63116_ok,t63117_ok]
  decide +kernel
def t33677 : CertTree := (.advance 2 4 t63112)
theorem t33677_ok : checkTreeNode 12 85 9 [1,0,4,5,0,3,7,0,0,6,2] [] [] t33677 = true := by
  dsimp only [t33677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63112_ok]
  decide +kernel
def t33676 : CertTree := (.conflictDup 0 3 9 11)
theorem t33676_ok : checkTreeNode 12 85 9 [1,5,4,0,0,3,0,0,7,8,2] [] [] t33676 = true := by
  decide +kernel
def t33675 : CertTree := (.advance 1 3 t63111)
theorem t33675_ok : checkTreeNode 12 85 9 [1,5,4,0,0,3,0,8,7,0,2] [] [] t33675 = true := by
  dsimp only [t33675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63111_ok]
  decide +kernel
def t33674 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e58841842082102),(1666,p 0x5a9421081a2108)] [])
theorem t33674_ok : checkTreeNode 12 85 9 [1,5,4,0,0,3,8,0,7,0,2] [] [] t33674 = true := by
  decide +kernel
def t33673 : CertTree := (.dual 20 [(1,p 0x172d492e992730839478c41862083102),(7,p 0x5a9444739c2108),(4,p 0x2239ce)] [])
theorem t33673_ok : checkTreeNode 12 85 9 [1,5,4,0,8,3,0,0,7,0,2] [] [] t33673 = true := by
  decide +kernel
def t33672 : CertTree := (.dual 10000 [(476,p 0x172d492e992730f18a40c51852882942),(476,p 0x2e5a924d320e61e3148),(596,p 0x2e5a924d120e61a2948),(119,p 0x2e5a924cf1ce61a2948),(595,p 0xb96a4933c7398314a)] [])
theorem t33672_ok : checkTreeNode 12 85 9 [1,5,4,8,0,3,0,0,7,0,2] [] [] t33672 = true := by
  decide +kernel
def t33671 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t33671_ok : checkTreeNode 12 85 9 [1,5,4,0,0,3,0,0,7,0,2] [8] [] t33671 = true := by
  decide +kernel
def t33670 : CertTree := (.conflictDup 0 3 9 11)
theorem t33670_ok : checkTreeNode 12 85 9 [1,5,4,0,0,3,0,7,0,8,2] [] [] t33670 = true := by
  decide +kernel
def t33669 : CertTree := (.advance 1 3 t63110)
theorem t33669_ok : checkTreeNode 12 85 9 [1,5,4,0,0,3,0,7,8,0,2] [] [] t33669 = true := by
  dsimp only [t33669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63110_ok]
  decide +kernel
def t33668 : CertTree := (.dual 2 [(1,p 0x174c94a06922106)] [])
theorem t33668_ok : checkTreeNode 12 85 9 [1,5,4,0,0,3,8,7,0,0,2] [] [] t33668 = true := by
  decide +kernel
def t33667 : CertTree := (.dual 10005 [(556,p 0x175cb4a0992730839468c41862083102),(2222,p 0x2e4a523c73982108),(1111,p 0xb92948739c2108),(2222,p 0x4a52)] [])
theorem t33667_ok : checkTreeNode 12 85 9 [1,5,4,0,8,3,0,7,0,0,2] [] [] t33667 = true := by
  decide +kernel
def t33666 : CertTree := (.dual 10000 [(238,p 0x175cb4a0990730f18a40c51862883142),(952,p 0x2eb92941120e61a2948),(477,p 0x2ea92941120e61a2948),(952,p 0x2ea9294111ce61a2948),(238,p 0x5c94a4294a)] [])
theorem t33666_ok : checkTreeNode 12 85 9 [1,5,4,8,0,3,0,7,0,0,2] [] [] t33666 = true := by
  decide +kernel
def t33665 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t33665_ok : checkTreeNode 12 85 9 [1,5,4,0,0,3,0,7,0,0,2] [8] [] t33665 = true := by
  decide +kernel
def t33496 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t33496_ok : checkTreeNode 12 85 9 [1,0,0,0,3,0,7,8,5,4,2] [] [] t33496 = true := by
  decide +kernel
def t33495 : CertTree := (.conflictDup 4 6 8 11)
theorem t33495_ok : checkTreeNode 12 85 9 [1,0,0,0,3,8,7,0,5,4,2] [] [] t33495 = true := by
  decide +kernel
def t33494 : CertTree := (.conflictDup 3 5 8 11)
theorem t33494_ok : checkTreeNode 12 85 9 [1,0,0,8,3,0,7,0,5,4,2] [] [] t33494 = true := by
  decide +kernel
def t33493 : CertTree := (.advance 8 10 t62828)
theorem t33493_ok : checkTreeNode 12 85 9 [1,0,8,0,3,0,7,0,5,4,2] [] [] t33493 = true := by
  dsimp only [t33493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62828_ok]
  decide +kernel
def t33492 : CertTree := (.conflictDup 0 2 8 10)
theorem t33492_ok : checkTreeNode 12 85 9 [1,8,0,0,3,0,7,0,5,4,2] [] [] t33492 = true := by
  decide +kernel
def t33491 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t33491_ok : checkTreeNode 12 85 9 [1,0,0,0,3,0,7,0,5,4,2] [8] [] t33491 = true := by
  decide +kernel
def t33490 : CertTree := (.dual 10000 [(909,p 0x2678e628d14830e1882),(909,p 0x2278e628b14830e1882),(227,p 0x2278c628b14830e1882),(228,p 0x89e318a14840e1882),(227,p 0x89a318a14840e1882)] [])
theorem t33490_ok : checkTreeNode 12 85 9 [1,0,7,0,3,0,0,8,5,4,2] [] [] t33490 = true := by
  decide +kernel
def t33489 : CertTree := (.advance 8 10 t62827)
theorem t33489_ok : checkTreeNode 12 85 9 [1,0,7,0,3,0,8,0,5,4,2] [] [] t33489 = true := by
  dsimp only [t33489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62827_ok]
  decide +kernel
def t33488 : CertTree := (.conflictDup 4 6 8 11)
theorem t33488_ok : checkTreeNode 12 85 9 [1,0,7,0,3,8,0,0,5,4,2] [] [] t33488 = true := by
  decide +kernel
def t33487 : CertTree := (.conflictDup 3 5 8 11)
theorem t33487_ok : checkTreeNode 12 85 9 [1,0,7,8,3,0,0,0,5,4,2] [] [] t33487 = true := by
  decide +kernel
def t33486 : CertTree := (.conflictDup 0 2 8 10)
theorem t33486_ok : checkTreeNode 12 85 9 [1,8,7,0,3,0,0,0,5,4,2] [] [] t33486 = true := by
  decide +kernel
def t33485 : CertTree := (.dual 48 [(2,p 0xbae990628f1883162882),(1,p 0xba688e628d1483122082),(2,p 0xba288e628d1083122082),(3,p 0x2289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t33485_ok : checkTreeNode 12 85 9 [1,0,7,0,3,0,0,0,5,4,2] [8] [] t33485 = true := by
  decide +kernel
def t16922 : CertTree := (.advance 5 7 t33683)
theorem t16922_ok : checkTreeNode 12 85 8 [1,0,4,0,0,3,5,0,6,7,2] [] [] t16922 = true := by
  dsimp only [t16922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33683_ok]
  decide +kernel
def t16921 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t16921_ok : checkTreeNode 12 85 8 [1,0,4,0,0,3,5,7,6,0,2] [] [] t16921 = true := by
  decide +kernel
def t16920 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t16920_ok : checkTreeNode 12 85 8 [1,0,4,0,7,3,5,0,6,0,2] [] [] t16920 = true := by
  decide +kernel
def t16919 : CertTree := (.dual 10001 [(1154,p 0x172d492e4a0e25061e394818a3122082),(769,p 0x5cb524421014a50e1882)] [])
theorem t16919_ok : checkTreeNode 12 85 8 [1,0,4,7,0,3,5,0,6,0,2] [] [] t16919 = true := by
  decide +kernel
def t16918 : CertTree := (.conflictDup 0 2 5 7)
theorem t16918_ok : checkTreeNode 12 85 8 [1,7,4,0,0,3,5,0,6,0,2] [] [] t16918 = true := by
  decide +kernel
def t16917 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t16917_ok : checkTreeNode 12 85 8 [1,0,4,0,0,3,5,0,6,0,2] [7] [] t16917 = true := by
  decide +kernel
def t16916 : CertTree := (.advance 5 7 t33682)
theorem t16916_ok : checkTreeNode 12 85 8 [1,0,4,6,0,3,5,0,0,7,2] [] [] t16916 = true := by
  dsimp only [t16916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33682_ok]
  decide +kernel
def t16915 : CertTree := (.dual 10001 [(1154,p 0x172d492e4a0e25061e394818a3122082),(769,p 0x5cb524421014a50e1882)] [])
theorem t16915_ok : checkTreeNode 12 85 8 [1,0,4,6,0,3,5,0,7,0,2] [] [] t16915 = true := by
  decide +kernel
def t16914 : CertTree := (.dual 10002 [(179,p 0x175cb4a05a4e2d2622414820a31a3082),(892,p 0x175cb4a04a4e25261e394818a3122082),(715,p 0x1725290e1882)] [])
theorem t16914_ok : checkTreeNode 12 85 8 [1,0,4,6,0,3,5,7,0,0,2] [] [] t16914 = true := by
  decide +kernel
def t16913 : CertTree := (.conflictDup 2 4 4 6)
theorem t16913_ok : checkTreeNode 12 85 8 [1,0,4,6,7,3,5,0,0,0,2] [] [] t16913 = true := by
  decide +kernel
def t16912 : CertTree := (.conflictDup 0 2 5 7)
theorem t16912_ok : checkTreeNode 12 85 8 [1,7,4,6,0,3,5,0,0,0,2] [] [] t16912 = true := by
  decide +kernel
def t16911 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394818a3162882),(1,p 0x2ebae4a0e21061e314814a3122082),(2,p 0x175d7210710830f18a4122082),(3,p 0xbae890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t16911_ok : checkTreeNode 12 85 8 [1,0,4,6,0,3,5,0,0,0,2] [7] [] t16911 = true := by
  decide +kernel
def t16910 : CertTree := (.advance 4 6 t33681)
theorem t16910_ok : checkTreeNode 12 85 8 [1,0,4,0,5,3,0,0,6,7,2] [] [] t16910 = true := by
  dsimp only [t16910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33681_ok]
  decide +kernel
def t16909 : CertTree := (.advance 4 6 t33680)
theorem t16909_ok : checkTreeNode 12 85 8 [1,0,4,0,5,3,0,7,6,0,2] [] [] t16909 = true := by
  dsimp only [t16909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33680_ok]
  decide +kernel
def t16908 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t16908_ok : checkTreeNode 12 85 8 [1,0,4,0,5,3,7,0,6,0,2] [] [] t16908 = true := by
  decide +kernel
def t16907 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t16907_ok : checkTreeNode 12 85 8 [1,0,4,7,5,3,0,0,6,0,2] [] [] t16907 = true := by
  decide +kernel
def t16906 : CertTree := (.conflictDup 0 2 4 6)
theorem t16906_ok : checkTreeNode 12 85 8 [1,7,4,0,5,3,0,0,6,0,2] [] [] t16906 = true := by
  decide +kernel
def t16905 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t16905_ok : checkTreeNode 12 85 8 [1,0,4,0,5,3,0,0,6,0,2] [7] [] t16905 = true := by
  decide +kernel
def t16904 : CertTree := (.advance 4 6 t33679)
theorem t16904_ok : checkTreeNode 12 85 8 [1,0,4,0,5,3,0,6,0,7,2] [] [] t16904 = true := by
  dsimp only [t16904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33679_ok]
  decide +kernel
def t16903 : CertTree := (.advance 4 6 t33678)
theorem t16903_ok : checkTreeNode 12 85 8 [1,0,4,0,5,3,0,6,7,0,2] [] [] t16903 = true := by
  dsimp only [t16903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33678_ok]
  decide +kernel
def t16902 : CertTree := (.dual 10002 [(625,p 0x175cb4a05a4e2d2614929120831a3082),(938,p 0x1725290e1882)] [])
theorem t16902_ok : checkTreeNode 12 85 8 [1,0,4,0,5,3,7,6,0,0,2] [] [] t16902 = true := by
  decide +kernel
def t16901 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t16901_ok : checkTreeNode 12 85 8 [1,0,4,7,5,3,0,6,0,0,2] [] [] t16901 = true := by
  decide +kernel
def t16900 : CertTree := (.conflictDup 0 2 4 6)
theorem t16900_ok : checkTreeNode 12 85 8 [1,7,4,0,5,3,0,6,0,0,2] [] [] t16900 = true := by
  decide +kernel
def t16899 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t16899_ok : checkTreeNode 12 85 8 [1,0,4,0,5,3,0,6,0,0,2] [7] [] t16899 = true := by
  decide +kernel
def t16898 : CertTree := (.dual 10003 [(1429,p 0x5d320e61e314818a3122082),(714,p 0xf1ce60a1082)] [])
theorem t16898_ok : checkTreeNode 12 85 8 [1,0,4,5,0,3,0,0,7,6,2] [] [] t16898 = true := by
  decide +kernel
def t16897 : CertTree := (.dual 10002 [(1111,p 0xb96941320e61e314818a3122082),(278,p 0xb92941120e61a314814a3122082),(278,p 0x5c94a0890730d14a4122082),(1111,p 0x39ce)] [])
theorem t16897_ok : checkTreeNode 12 85 8 [1,0,4,5,0,3,0,7,0,6,2] [] [] t16897 = true := by
  decide +kernel
def t16896 : CertTree := (.advance 9 11 t33677)
theorem t16896_ok : checkTreeNode 12 85 8 [1,0,4,5,0,3,7,0,0,6,2] [] [] t16896 = true := by
  dsimp only [t16896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33677_ok]
  decide +kernel
def t16895 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t16895_ok : checkTreeNode 12 85 8 [1,0,4,5,7,3,0,0,0,6,2] [] [] t16895 = true := by
  decide +kernel
def t16894 : CertTree := (.conflictDup 0 2 9 11)
theorem t16894_ok : checkTreeNode 12 85 8 [1,7,4,5,0,3,0,0,0,6,2] [] [] t16894 = true := by
  decide +kernel
def t16893 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t16893_ok : checkTreeNode 12 85 8 [1,0,4,5,0,3,0,0,0,6,2] [7] [] t16893 = true := by
  decide +kernel
def t16892 : CertTree := (.conflictDup 1 3 9 11)
theorem t16892_ok : checkTreeNode 12 85 8 [1,5,4,0,0,3,0,0,0,7,2] [] [] t16892 = true := by
  decide +kernel
def t16891 : CertTree := (.branch false t33671 [(3,t33672),(4,t33673),(6,t33674),(7,t33675),(9,t33676)])
theorem t16891_ok : checkTreeNode 12 85 8 [1,5,4,0,0,3,0,0,7,0,2] [] [] t16891 = true := by
  dsimp only [t16891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33671_ok,t33672_ok,t33673_ok,t33674_ok,t33675_ok,t33676_ok]
  decide +kernel
def t16890 : CertTree := (.branch false t33665 [(3,t33666),(4,t33667),(6,t33668),(8,t33669),(9,t33670)])
theorem t16890_ok : checkTreeNode 12 85 8 [1,5,4,0,0,3,0,7,0,0,2] [] [] t16890 = true := by
  dsimp only [t16890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33665_ok,t33666_ok,t33667_ok,t33668_ok,t33669_ok,t33670_ok]
  decide +kernel
def t16889 : CertTree := (.conflictDup 0 3 5 7)
theorem t16889_ok : checkTreeNode 12 85 8 [1,5,4,0,0,3,7,0,0,0,2] [] [] t16889 = true := by
  decide +kernel
def t16888 : CertTree := (.conflictDup 0 3 4 6)
theorem t16888_ok : checkTreeNode 12 85 8 [1,5,4,0,7,3,0,0,0,0,2] [] [] t16888 = true := by
  decide +kernel
def t16887 : CertTree := (.dual 10001 [(1667,p 0xbae9a241cc3462902946),(833,p 0x175d3448398314a)] [])
theorem t16887_ok : checkTreeNode 12 85 8 [1,5,4,7,0,3,0,0,0,0,2] [] [] t16887 = true := by
  decide +kernel
def t16886 : CertTree := (.dual 48 [(2,p 0x5d75d724e62278c41852082902),(1,p 0x5d75d320e61e68a41842082102),(2,p 0x5d75d120e61e68841842082102),(3,p 0x5d74511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t16886_ok : checkTreeNode 12 85 8 [1,5,4,0,0,3,0,0,0,0,2] [7] [] t16886 = true := by
  decide +kernel
def t16836 : CertTree := (.dual 2 [(1,p 0x44d18c51638a1082)] [])
theorem t16836_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,0,7,5,4,2] [] [] t16836 = true := by
  decide +kernel
def t16835 : CertTree := (.branch false t33491 [(1,t33492),(2,t33493),(3,t33494),(5,t33495),(7,t33496)])
theorem t16835_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,7,0,5,4,2] [] [] t16835 = true := by
  dsimp only [t16835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33491_ok,t33492_ok,t33493_ok,t33494_ok,t33495_ok,t33496_ok]
  decide +kernel
def t16834 : CertTree := (.dual 10001 [(1667,p 0xba239cc1ce51a58e1882),(1666,p 0x111ce71238a1082)] [])
theorem t16834_ok : checkTreeNode 12 85 8 [1,0,0,0,3,7,0,0,5,4,2] [] [] t16834 = true := by
  decide +kernel
def t16833 : CertTree := (.dual 9998 [(714,p 0xbae99062873106962882),(715,p 0x44f34631448a1082),(1428,p 0x113c631838a1082)] [])
theorem t16833_ok : checkTreeNode 12 85 8 [1,0,0,7,3,0,0,0,5,4,2] [] [] t16833 = true := by
  decide +kernel
def t16832 : CertTree := (.branch false t33485 [(1,t33486),(3,t33487),(5,t33488),(6,t33489),(7,t33490)])
theorem t16832_ok : checkTreeNode 12 85 8 [1,0,7,0,3,0,0,0,5,4,2] [] [] t16832 = true := by
  dsimp only [t16832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33485_ok,t33486_ok,t33487_ok,t33488_ok,t33489_ok,t33490_ok]
  decide +kernel
def t16831 : CertTree := (.dual 4 [(1,p 0x4cf34631458e18c4),(1,p 0x113cd18c51618c6),(1,p 0x44739c18c6),(1,p 0x39ce)] [])
theorem t16831_ok : checkTreeNode 12 85 8 [1,7,0,0,3,0,0,0,5,4,2] [] [] t16831 = true := by
  decide +kernel
def t16830 : CertTree := (.dual 48 [(2,p 0x175d320c51e6962882),(1,p 0x174d11cc51a5922082),(2,p 0x174511cc51a4922082),(3,p 0x1144f18c51638e1882),(1,p 0x89e318c10840a1082)] [])
theorem t16830_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,0,0,5,4,2] [7] [] t16830 = true := by
  decide +kernel
def t7848 : CertTree := (.conflictDup 5 7 9 11)
theorem t7848_ok : checkTreeNode 12 85 7 [1,0,4,0,0,3,5,0,0,6,2] [] [] t7848 = true := by
  decide +kernel
def t7847 : CertTree := (.branch false t16917 [(1,t16918),(3,t16919),(4,t16920),(7,t16921),(9,t16922)])
theorem t7847_ok : checkTreeNode 12 85 7 [1,0,4,0,0,3,5,0,6,0,2] [] [] t7847 = true := by
  dsimp only [t7847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16917_ok,t16918_ok,t16919_ok,t16920_ok,t16921_ok,t16922_ok]
  decide +kernel
def t7846 : CertTree := (.dual 10000 [(273,p 0x2eb96940b49c5a4c4512083162882),(454,p 0x2eb96940b49c5a4c44d1883122082),(1273,p 0x2e4a5234910830e1882)] [])
theorem t7846_ok : checkTreeNode 12 85 7 [1,0,4,0,0,3,5,6,0,0,2] [] [] t7846 = true := by
  decide +kernel
def t7845 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d0616829120831e3882),(1250,p 0x2eba2420e14840e1882)] [])
theorem t7845_ok : checkTreeNode 12 85 7 [1,0,4,0,6,3,5,0,0,0,2] [] [] t7845 = true := by
  decide +kernel
def t7844 : CertTree := (.branch false t16911 [(1,t16912),(4,t16913),(7,t16914),(8,t16915),(9,t16916)])
theorem t7844_ok : checkTreeNode 12 85 7 [1,0,4,6,0,3,5,0,0,0,2] [] [] t7844 = true := by
  dsimp only [t7844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16911_ok,t16912_ok,t16913_ok,t16914_ok,t16915_ok,t16916_ok]
  decide +kernel
def t7843 : CertTree := (.dual 10001 [(1667,p 0x2eba64a0e21061e58841842082102),(1666,p 0x5d321081a2108)] [])
theorem t7843_ok : checkTreeNode 12 85 7 [1,6,4,0,0,3,5,0,0,0,2] [] [] t7843 = true := by
  decide +kernel
def t7842 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f1883162882),(1,p 0x5d75c941c420c3cd1483122082),(2,p 0x5d75c841c420c3cd1083122082),(3,p 0xbae890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t7842_ok : checkTreeNode 12 85 7 [1,0,4,0,0,3,5,0,0,0,2] [6] [] t7842 = true := by
  decide +kernel
def t7841 : CertTree := (.conflictDup 4 6 9 11)
theorem t7841_ok : checkTreeNode 12 85 7 [1,0,4,0,5,3,0,0,0,6,2] [] [] t7841 = true := by
  decide +kernel
def t7840 : CertTree := (.branch false t16905 [(1,t16906),(3,t16907),(6,t16908),(7,t16909),(9,t16910)])
theorem t7840_ok : checkTreeNode 12 85 7 [1,0,4,0,5,3,0,0,6,0,2] [] [] t7840 = true := by
  dsimp only [t7840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16905_ok,t16906_ok,t16907_ok,t16908_ok,t16909_ok,t16910_ok]
  decide +kernel
def t7839 : CertTree := (.branch false t16899 [(1,t16900),(3,t16901),(6,t16902),(8,t16903),(9,t16904)])
theorem t7839_ok : checkTreeNode 12 85 7 [1,0,4,0,5,3,0,6,0,0,2] [] [] t7839 = true := by
  dsimp only [t7839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16899_ok,t16900_ok,t16901_ok,t16902_ok,t16903_ok,t16904_ok]
  decide +kernel
def t7838 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d0616829120831e3882),(1250,p 0x2eba2420e14840e1882)] [])
theorem t7838_ok : checkTreeNode 12 85 7 [1,0,4,0,5,3,6,0,0,0,2] [] [] t7838 = true := by
  decide +kernel
def t7837 : CertTree := (.dual 48 [(2,p 0x175d75c939841ca1ce4162882),(1,p 0xbaeba641cc1ce5122082),(2,p 0xbaeba241cc1ce5122082),(3,p 0x5d74511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t7837_ok : checkTreeNode 12 85 7 [1,0,4,6,5,3,0,0,0,0,2] [] [] t7837 = true := by
  decide +kernel
def t7836 : CertTree := (.dual 33 [(1,p 0x2ebae992730939478e41862083102),(1,p 0x2ebae992730839468c41862083102),(7,p 0x174d13c73982108),(7,p 0xaa64210)] [])
theorem t7836_ok : checkTreeNode 12 85 7 [1,6,4,0,5,3,0,0,0,0,2] [] [] t7836 = true := by
  decide +kernel
def t7835 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f1883162882),(1,p 0x5d75d320e60e728d1483122082),(2,p 0x5d75d120e60e728d1083122082),(3,p 0xbae8a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t7835_ok : checkTreeNode 12 85 7 [1,0,4,0,5,3,0,0,0,0,2] [6] [] t7835 = true := by
  decide +kernel
def t7834 : CertTree := (.branch false t16893 [(1,t16894),(4,t16895),(6,t16896),(7,t16897),(8,t16898)])
theorem t7834_ok : checkTreeNode 12 85 7 [1,0,4,5,0,3,0,0,0,6,2] [] [] t7834 = true := by
  dsimp only [t7834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16893_ok,t16894_ok,t16895_ok,t16896_ok,t16897_ok,t16898_ok]
  decide +kernel
def t7833 : CertTree := (.dual 10002 [(682,p 0x2e5a925d324e61e314818a3122082),(682,p 0x2e5a9255320e61e314818a3122082),(454,p 0x5cb52489e39cc14a50e1882),(227,p 0xb52839ce)] [])
theorem t7833_ok : checkTreeNode 12 85 7 [1,0,4,5,0,3,0,0,6,0,2] [] [] t7833 = true := by
  decide +kernel
def t7832 : CertTree := (.dual 10005 [(31,p 0x2eb9694172ce622414820a31a3082),(1227,p 0x2eb96941320e61e314818a3122082),(184,p 0x2eb92941120e61a314814a3122082),(306,p 0xb9294911ce60e1882),(491,p 0xb52839ce)] [])
theorem t7832_ok : checkTreeNode 12 85 7 [1,0,4,5,0,3,0,6,0,0,2] [] [] t7832 = true := by
  decide +kernel
def t7831 : CertTree := (.conflictDup 2 4 5 7)
theorem t7831_ok : checkTreeNode 12 85 7 [1,0,4,5,0,3,6,0,0,0,2] [] [] t7831 = true := by
  decide +kernel
def t7830 : CertTree := (.conflictDup 2 4 4 6)
theorem t7830_ok : checkTreeNode 12 85 7 [1,0,4,5,6,3,0,0,0,0,2] [] [] t7830 = true := by
  decide +kernel
def t7829 : CertTree := (.dual 10002 [(55,p 0x2ebaeb9273111ca40c51862883142),(164,p 0x2ebaeb9273111ca40c51852882942),(54,p 0x2ebae990731118a40c51852882942),(765,p 0xbaeba641cc3c62902946),(55,p 0xbaeaa241cc3c62902946),(492,p 0x5d74511ce61a2948),(328,p 0x174d13c7398294a),(218,p 0x5a9444739c294a)] [])
theorem t7829_ok : checkTreeNode 12 85 7 [1,6,4,5,0,3,0,0,0,0,2] [] [] t7829 = true := by
  decide +kernel
def t7828 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394818a3162882),(1,p 0x5d75d320e61e314814a3122082),(2,p 0x2ebae890730f18a4122082),(3,p 0x2eba288e730d14a40e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t7828_ok : checkTreeNode 12 85 7 [1,0,4,5,0,3,0,0,0,0,2] [6] [] t7828 = true := by
  decide +kernel
def t7827 : CertTree := (.branch false t16886 [(3,t16887),(4,t16888),(6,t16889),(7,t16890),(8,t16891),(9,t16892)])
theorem t7827_ok : checkTreeNode 12 85 7 [1,5,4,0,0,3,0,0,0,0,2] [] [] t7827 = true := by
  dsimp only [t7827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16886_ok,t16887_ok,t16888_ok,t16889_ok,t16890_ok,t16891_ok,t16892_ok]
  decide +kernel
def t7818 : CertTree := (.branch false t16830 [(1,t16831),(2,t16832),(3,t16833),(5,t16834),(6,t16835),(7,t16836)])
theorem t7818_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,0,0,5,4,2] [] [] t7818 = true := by
  dsimp only [t7818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16830_ok,t16831_ok,t16832_ok,t16833_ok,t16834_ok,t16835_ok,t16836_ok]
  decide +kernel
def t3015 : CertTree := (.branch false t7842 [(1,t7843),(3,t7844),(4,t7845),(7,t7846),(8,t7847),(9,t7848)])
theorem t3015_ok : checkTreeNode 12 85 6 [1,0,4,0,0,3,5,0,0,0,2] [] [] t3015 = true := by
  dsimp only [t3015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7842_ok,t7843_ok,t7844_ok,t7845_ok,t7846_ok,t7847_ok,t7848_ok]
  decide +kernel
def t3014 : CertTree := (.branch false t7835 [(1,t7836),(3,t7837),(6,t7838),(7,t7839),(8,t7840),(9,t7841)])
theorem t3014_ok : checkTreeNode 12 85 6 [1,0,4,0,5,3,0,0,0,0,2] [] [] t3014 = true := by
  dsimp only [t3014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7835_ok,t7836_ok,t7837_ok,t7838_ok,t7839_ok,t7840_ok,t7841_ok]
  decide +kernel
def t3013 : CertTree := (.branch false t7828 [(1,t7829),(4,t7830),(6,t7831),(7,t7832),(8,t7833),(9,t7834)])
theorem t3013_ok : checkTreeNode 12 85 6 [1,0,4,5,0,3,0,0,0,0,2] [] [] t3013 = true := by
  dsimp only [t3013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7828_ok,t7829_ok,t7830_ok,t7831_ok,t7832_ok,t7833_ok,t7834_ok]
  decide +kernel
def t3012 : CertTree := (.advance 0 2 t7827)
theorem t3012_ok : checkTreeNode 12 85 6 [1,5,4,0,0,3,0,0,0,0,2] [] [] t3012 = true := by
  dsimp only [t3012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7827_ok]
  decide +kernel
def t3011 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f1883162882),(1,p 0xbaeba641cc3cd1483122082),(2,p 0xbaeba241cc3cd1083122082),(3,p 0x2eba288e730d14840e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t3011_ok : checkTreeNode 12 85 6 [1,0,4,0,0,3,0,0,0,0,2] [5] [] t3011 = true := by
  decide +kernel
def t3009 : CertTree := (.advance 9 11 t7818)
theorem t3009_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,0,0,5,4,2] [] [] t3009 = true := by
  dsimp only [t3009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7818_ok]
  decide +kernel
end Pure12L85
