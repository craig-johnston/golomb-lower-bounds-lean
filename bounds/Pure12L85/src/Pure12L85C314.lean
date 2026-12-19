import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211037 : CertTree := (.conflictDup 2 5 7 10)
theorem t211037_ok : checkTreeNode 12 85 18 [1,11,10,4,16,3,5,17,6,7,2] [] [] t211037 = true := by
  decide +kernel
def t211036 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t211036_ok : checkTreeNode 12 85 18 [1,11,10,4,16,3,5,0,6,7,2] [17] [] t211036 = true := by
  decide +kernel
def t210614 : CertTree := (.conflictDup 0 3 7 9)
theorem t210614_ok : checkTreeNode 12 85 17 [1,11,10,4,0,3,5,16,6,7,2] [] [] t210614 = true := by
  decide +kernel
def t210613 : CertTree := (.branch false t211036 [(7,t211037)])
theorem t210613_ok : checkTreeNode 12 85 17 [1,11,10,4,16,3,5,0,6,7,2] [] [] t210613 = true := by
  dsimp only [t210613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211036_ok,t211037_ok]
  decide +kernel
def t210612 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t210612_ok : checkTreeNode 12 85 17 [1,11,10,4,0,3,5,0,6,7,2] [16] [] t210612 = true := by
  decide +kernel
def t209418 : CertTree := (.branch false t210612 [(4,t210613),(7,t210614)])
theorem t209418_ok : checkTreeNode 12 85 16 [1,11,10,4,0,3,5,0,6,7,2] [] [] t209418 = true := by
  dsimp only [t209418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210612_ok,t210613_ok,t210614_ok]
  decide +kernel
def t205498 : CertTree := (.advance 8 11 t209418)
theorem t205498_ok : checkTreeNode 12 85 15 [1,11,10,4,0,3,5,0,6,7,2] [] [] t205498 = true := by
  dsimp only [t205498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209418_ok]
  decide +kernel
def t205497 : CertTree := (.conflictDup 0 4 7 10)
theorem t205497_ok : checkTreeNode 12 85 15 [1,10,12,4,0,3,5,14,6,7,2] [] [] t205497 = true := by
  decide +kernel
def t205496 : CertTree := (.conflictDup 1 3 4 7)
theorem t205496_ok : checkTreeNode 12 85 15 [1,10,12,4,14,3,5,0,6,7,2] [] [] t205496 = true := by
  decide +kernel
def t205495 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t205495_ok : checkTreeNode 12 85 15 [1,10,12,4,0,3,5,0,6,7,2] [14] [] t205495 = true := by
  decide +kernel
def t195169 : CertTree := (.advance 2 4 t205498)
theorem t195169_ok : checkTreeNode 12 85 14 [1,11,10,4,0,3,5,0,6,7,2] [] [] t195169 = true := by
  dsimp only [t195169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205498_ok]
  decide +kernel
def t195168 : CertTree := (.branch false t205495 [(4,t205496),(7,t205497)])
theorem t195168_ok : checkTreeNode 12 85 14 [1,10,12,4,0,3,5,0,6,7,2] [] [] t195168 = true := by
  dsimp only [t195168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205495_ok,t205496_ok,t205497_ok]
  decide +kernel
def t195167 : CertTree := (.conflictDup 4 7 8 11)
theorem t195167_ok : checkTreeNode 12 85 14 [1,6,0,4,13,3,5,12,10,9,2] [] [] t195167 = true := by
  decide +kernel
def t195166 : CertTree := (.conflictDup 1 3 8 10)
theorem t195166_ok : checkTreeNode 12 85 14 [1,6,13,4,0,3,5,12,10,9,2] [] [] t195166 = true := by
  decide +kernel
def t195165 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195165_ok : checkTreeNode 12 85 14 [1,6,0,4,0,3,5,12,10,9,2] [13] [] t195165 = true := by
  decide +kernel
def t195164 : CertTree := (.conflictDup 4 7 8 10)
theorem t195164_ok : checkTreeNode 12 85 14 [1,6,0,4,13,3,5,10,12,9,2] [] [] t195164 = true := by
  decide +kernel
def t195163 : CertTree := (.conflictDup 1 4 8 11)
theorem t195163_ok : checkTreeNode 12 85 14 [1,6,13,4,0,3,5,10,12,9,2] [] [] t195163 = true := by
  decide +kernel
def t195162 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195162_ok : checkTreeNode 12 85 14 [1,6,0,4,0,3,5,10,12,9,2] [13] [] t195162 = true := by
  decide +kernel
def t174095 : CertTree := (.advance 8 10 t195169)
theorem t174095_ok : checkTreeNode 12 85 13 [1,11,10,4,0,3,5,0,6,7,2] [] [] t174095 = true := by
  dsimp only [t174095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195169_ok]
  decide +kernel
def t174094 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t174094_ok : checkTreeNode 12 85 13 [1,10,0,4,0,3,5,12,6,7,2] [] [] t174094 = true := by
  decide +kernel
def t174093 : CertTree := (.conflictDup 4 6 8 11)
theorem t174093_ok : checkTreeNode 12 85 13 [1,10,0,4,12,3,5,0,6,7,2] [] [] t174093 = true := by
  decide +kernel
def t174092 : CertTree := (.advance 8 10 t195168)
theorem t174092_ok : checkTreeNode 12 85 13 [1,10,12,4,0,3,5,0,6,7,2] [] [] t174092 = true := by
  dsimp only [t174092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195168_ok]
  decide +kernel
def t174091 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t174091_ok : checkTreeNode 12 85 13 [1,10,0,4,0,3,5,0,6,7,2] [12] [] t174091 = true := by
  decide +kernel
def t174090 : CertTree := (.branch false t195165 [(2,t195166),(4,t195167)])
theorem t174090_ok : checkTreeNode 12 85 13 [1,6,0,4,0,3,5,12,10,9,2] [] [] t174090 = true := by
  dsimp only [t174090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195165_ok,t195166_ok,t195167_ok]
  decide +kernel
def t174089 : CertTree := (.conflictDup 3 6 8 10)
theorem t174089_ok : checkTreeNode 12 85 13 [1,6,0,4,12,3,5,0,10,9,2] [] [] t174089 = true := by
  decide +kernel
def t174088 : CertTree := (.conflictDup 0 3 8 10)
theorem t174088_ok : checkTreeNode 12 85 13 [1,6,12,4,0,3,5,0,10,9,2] [] [] t174088 = true := by
  decide +kernel
def t174087 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t174087_ok : checkTreeNode 12 85 13 [1,6,0,4,0,3,5,0,10,9,2] [12] [] t174087 = true := by
  decide +kernel
def t174086 : CertTree := (.branch false t195162 [(2,t195163),(4,t195164)])
theorem t174086_ok : checkTreeNode 12 85 13 [1,6,0,4,0,3,5,10,12,9,2] [] [] t174086 = true := by
  dsimp only [t174086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195162_ok,t195163_ok,t195164_ok]
  decide +kernel
def t174085 : CertTree := (.conflictDup 4 6 6 8)
theorem t174085_ok : checkTreeNode 12 85 13 [1,6,0,4,12,3,5,10,0,9,2] [] [] t174085 = true := by
  decide +kernel
def t174084 : CertTree := (.conflictDup 1 3 5 8)
theorem t174084_ok : checkTreeNode 12 85 13 [1,6,12,4,0,3,5,10,0,9,2] [] [] t174084 = true := by
  decide +kernel
def t174083 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t174083_ok : checkTreeNode 12 85 13 [1,6,0,4,0,3,5,10,0,9,2] [12] [] t174083 = true := by
  decide +kernel
def t174082 : CertTree := (.conflictDup 6 8 8 11)
theorem t174082_ok : checkTreeNode 12 85 13 [1,0,5,4,0,3,7,12,11,6,2] [] [] t174082 = true := by
  decide +kernel
def t174081 : CertTree := (.conflictDup 3 6 8 11)
theorem t174081_ok : checkTreeNode 12 85 13 [1,0,5,4,12,3,7,0,11,6,2] [] [] t174081 = true := by
  decide +kernel
def t174080 : CertTree := (.conflictDup 1 3 8 10)
theorem t174080_ok : checkTreeNode 12 85 13 [1,12,5,4,0,3,7,0,11,6,2] [] [] t174080 = true := by
  decide +kernel
def t174079 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t174079_ok : checkTreeNode 12 85 13 [1,0,5,4,0,3,7,0,11,6,2] [12] [] t174079 = true := by
  decide +kernel
def t174078 : CertTree := (.conflictDup 6 8 8 10)
theorem t174078_ok : checkTreeNode 12 85 13 [1,0,5,4,0,3,7,11,12,6,2] [] [] t174078 = true := by
  decide +kernel
def t174077 : CertTree := (.conflictDup 2 5 5 8)
theorem t174077_ok : checkTreeNode 12 85 13 [1,0,5,4,12,3,7,11,0,6,2] [] [] t174077 = true := by
  decide +kernel
def t174076 : CertTree := (.conflictDup 0 3 6 8)
theorem t174076_ok : checkTreeNode 12 85 13 [1,12,5,4,0,3,7,11,0,6,2] [] [] t174076 = true := by
  decide +kernel
def t174075 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t174075_ok : checkTreeNode 12 85 13 [1,0,5,4,0,3,7,11,0,6,2] [12] [] t174075 = true := by
  decide +kernel
def t140098 : CertTree := (.conflictDup 5 8 8 11)
theorem t140098_ok : checkTreeNode 12 85 12 [1,6,0,4,0,3,11,5,9,8,2] [] [] t140098 = true := by
  decide +kernel
def t140097 : CertTree := (.conflictDup 4 6 7 9)
theorem t140097_ok : checkTreeNode 12 85 12 [1,6,0,4,11,3,0,5,9,8,2] [] [] t140097 = true := by
  decide +kernel
def t140096 : CertTree := (.conflictDup 1 3 8 10)
theorem t140096_ok : checkTreeNode 12 85 12 [1,6,11,4,0,3,0,5,9,8,2] [] [] t140096 = true := by
  decide +kernel
def t140095 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t140095_ok : checkTreeNode 12 85 12 [1,6,0,4,0,3,0,5,9,8,2] [11] [] t140095 = true := by
  decide +kernel
def t140094 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t140094_ok : checkTreeNode 12 85 12 [1,6,0,4,0,3,9,5,11,8,2] [] [] t140094 = true := by
  decide +kernel
def t140093 : CertTree := (.conflictDup 4 6 6 8)
theorem t140093_ok : checkTreeNode 12 85 12 [1,6,0,4,11,3,9,5,0,8,2] [] [] t140093 = true := by
  decide +kernel
def t140092 : CertTree := (.conflictDup 1 3 5 8)
theorem t140092_ok : checkTreeNode 12 85 12 [1,6,11,4,0,3,9,5,0,8,2] [] [] t140092 = true := by
  decide +kernel
def t140091 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t140091_ok : checkTreeNode 12 85 12 [1,6,0,4,0,3,9,5,0,8,2] [11] [] t140091 = true := by
  decide +kernel
def t140090 : CertTree := (.conflictDup 3 6 7 9)
theorem t140090_ok : checkTreeNode 12 85 12 [1,6,0,4,9,3,0,5,11,8,2] [] [] t140090 = true := by
  decide +kernel
def t140089 : CertTree := (.conflictDup 3 6 6 8)
theorem t140089_ok : checkTreeNode 12 85 12 [1,6,0,4,9,3,11,5,0,8,2] [] [] t140089 = true := by
  decide +kernel
def t140088 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t140088_ok : checkTreeNode 12 85 12 [1,6,11,4,9,3,0,5,0,8,2] [] [] t140088 = true := by
  decide +kernel
def t140087 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t140087_ok : checkTreeNode 12 85 12 [1,6,0,4,9,3,0,5,0,8,2] [11] [] t140087 = true := by
  decide +kernel
def t140086 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t140086_ok : checkTreeNode 12 85 12 [1,0,10,4,0,3,5,11,6,7,2] [] [] t140086 = true := by
  decide +kernel
def t140085 : CertTree := (.conflictDup 3 5 8 11)
theorem t140085_ok : checkTreeNode 12 85 12 [1,0,10,4,11,3,5,0,6,7,2] [] [] t140085 = true := by
  decide +kernel
def t140084 : CertTree := (.advance 0 2 t174095)
theorem t140084_ok : checkTreeNode 12 85 12 [1,11,10,4,0,3,5,0,6,7,2] [] [] t140084 = true := by
  dsimp only [t140084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174095_ok]
  decide +kernel
def t140083 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t140083_ok : checkTreeNode 12 85 12 [1,0,10,4,0,3,5,0,6,7,2] [11] [] t140083 = true := by
  decide +kernel
def t140082 : CertTree := (.branch false t174091 [(2,t174092),(4,t174093),(7,t174094)])
theorem t140082_ok : checkTreeNode 12 85 12 [1,10,0,4,0,3,5,0,6,7,2] [] [] t140082 = true := by
  dsimp only [t140082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174091_ok,t174092_ok,t174093_ok,t174094_ok]
  decide +kernel
def t140081 : CertTree := (.dual 8 [(1,p 0x2e4a0e25061e394818a3122082)] [])
theorem t140081_ok : checkTreeNode 12 85 12 [1,0,6,4,0,3,5,0,11,7,2] [] [] t140081 = true := by
  decide +kernel
def t140080 : CertTree := (.dual 9996 [(526,p 0x5cb4a05a4e2d262241481ca31a3082),(263,p 0x5cb4a04a4e25261e394818a3122082),(1579,p 0x25290a1082)] [])
theorem t140080_ok : checkTreeNode 12 85 12 [1,0,6,4,0,3,5,11,0,7,2] [] [] t140080 = true := by
  decide +kernel
def t140079 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t140079_ok : checkTreeNode 12 85 12 [1,0,6,4,11,3,5,0,0,7,2] [] [] t140079 = true := by
  decide +kernel
def t140078 : CertTree := (.dual 10002 [(1667,p 0x174c841c420c3c62902946),(3333,p 0x264210)] [])
theorem t140078_ok : checkTreeNode 12 85 12 [1,11,6,4,0,3,5,0,0,7,2] [] [] t140078 = true := by
  decide +kernel
def t140077 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t140077_ok : checkTreeNode 12 85 12 [1,0,6,4,0,3,5,0,0,7,2] [11] [] t140077 = true := by
  decide +kernel
def t140076 : CertTree := (.branch false t174087 [(2,t174088),(4,t174089),(7,t174090)])
theorem t140076_ok : checkTreeNode 12 85 12 [1,6,0,4,0,3,5,0,10,9,2] [] [] t140076 = true := by
  dsimp only [t140076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174087_ok,t174088_ok,t174089_ok,t174090_ok]
  decide +kernel
def t140075 : CertTree := (.branch false t174083 [(2,t174084),(4,t174085),(8,t174086)])
theorem t140075_ok : checkTreeNode 12 85 12 [1,6,0,4,0,3,5,10,0,9,2] [] [] t140075 = true := by
  dsimp only [t140075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174083_ok,t174084_ok,t174085_ok,t174086_ok]
  decide +kernel
def t140074 : CertTree := (.conflictDup 5 8 8 10)
theorem t140074_ok : checkTreeNode 12 85 12 [1,6,0,4,0,3,5,11,9,10,2] [] [] t140074 = true := by
  decide +kernel
def t140073 : CertTree := (.conflictDup 4 7 8 10)
theorem t140073_ok : checkTreeNode 12 85 12 [1,6,0,4,11,3,5,0,9,10,2] [] [] t140073 = true := by
  decide +kernel
def t140072 : CertTree := (.conflictDup 1 4 8 11)
theorem t140072_ok : checkTreeNode 12 85 12 [1,6,11,4,0,3,5,0,9,10,2] [] [] t140072 = true := by
  decide +kernel
def t140071 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t140071_ok : checkTreeNode 12 85 12 [1,6,0,4,0,3,5,0,9,10,2] [11] [] t140071 = true := by
  decide +kernel
def t140070 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t140070_ok : checkTreeNode 12 85 12 [1,6,0,4,0,3,5,9,11,10,2] [] [] t140070 = true := by
  decide +kernel
def t140069 : CertTree := (.conflictDup 4 6 6 8)
theorem t140069_ok : checkTreeNode 12 85 12 [1,6,0,4,11,3,5,9,0,10,2] [] [] t140069 = true := by
  decide +kernel
def t140068 : CertTree := (.conflictDup 1 3 5 8)
theorem t140068_ok : checkTreeNode 12 85 12 [1,6,11,4,0,3,5,9,0,10,2] [] [] t140068 = true := by
  decide +kernel
def t140067 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t140067_ok : checkTreeNode 12 85 12 [1,6,0,4,0,3,5,9,0,10,2] [11] [] t140067 = true := by
  decide +kernel
def t140066 : CertTree := (.branch false t174079 [(1,t174080),(4,t174081),(7,t174082)])
theorem t140066_ok : checkTreeNode 12 85 12 [1,0,5,4,0,3,7,0,11,6,2] [] [] t140066 = true := by
  dsimp only [t140066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174079_ok,t174080_ok,t174081_ok,t174082_ok]
  decide +kernel
def t140065 : CertTree := (.branch false t174075 [(1,t174076),(4,t174077),(8,t174078)])
theorem t140065_ok : checkTreeNode 12 85 12 [1,0,5,4,0,3,7,11,0,6,2] [] [] t140065 = true := by
  dsimp only [t140065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174075_ok,t174076_ok,t174077_ok,t174078_ok]
  decide +kernel
def t140064 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t140064_ok : checkTreeNode 12 85 12 [1,0,5,4,11,3,7,0,0,6,2] [] [] t140064 = true := by
  decide +kernel
def t140063 : CertTree := (.dual 10002 [(1667,p 0x174c841c420c3c62902946),(3333,p 0x264210)] [])
theorem t140063_ok : checkTreeNode 12 85 12 [1,11,5,4,0,3,7,0,0,6,2] [] [] t140063 = true := by
  decide +kernel
def t140062 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t140062_ok : checkTreeNode 12 85 12 [1,0,5,4,0,3,7,0,0,6,2] [11] [] t140062 = true := by
  decide +kernel
def t101254 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t101254_ok : checkTreeNode 12 85 11 [1,0,7,4,0,3,9,5,10,6,2] [] [] t101254 = true := by
  decide +kernel
def t101253 : CertTree := (.conflictDup 3 5 6 8)
theorem t101253_ok : checkTreeNode 12 85 11 [1,0,7,4,10,3,9,5,0,6,2] [] [] t101253 = true := by
  decide +kernel
def t101252 : CertTree := (.conflictDup 1 3 5 8)
theorem t101252_ok : checkTreeNode 12 85 11 [1,10,7,4,0,3,9,5,0,6,2] [] [] t101252 = true := by
  decide +kernel
def t101251 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t101251_ok : checkTreeNode 12 85 11 [1,0,7,4,0,3,9,5,0,6,2] [10] [] t101251 = true := by
  decide +kernel
def t101250 : CertTree := (.conflictDup 4 6 9 11)
theorem t101250_ok : checkTreeNode 12 85 11 [1,7,0,4,9,3,0,5,6,10,2] [] [] t101250 = true := by
  decide +kernel
def t101249 : CertTree := (.conflictDup 3 5 5 7)
theorem t101249_ok : checkTreeNode 12 85 11 [1,7,0,4,9,3,10,5,6,0,2] [] [] t101249 = true := by
  decide +kernel
def t101248 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t101248_ok : checkTreeNode 12 85 11 [1,7,10,4,9,3,0,5,6,0,2] [] [] t101248 = true := by
  decide +kernel
def t101247 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t101247_ok : checkTreeNode 12 85 11 [1,7,0,4,9,3,0,5,6,0,2] [10] [] t101247 = true := by
  decide +kernel
def t101246 : CertTree := (.branch false t140095 [(2,t140096),(4,t140097),(6,t140098)])
theorem t101246_ok : checkTreeNode 12 85 11 [1,6,0,4,0,3,0,5,9,8,2] [] [] t101246 = true := by
  dsimp only [t101246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140095_ok,t140096_ok,t140097_ok,t140098_ok]
  decide +kernel
def t101245 : CertTree := (.branch false t140091 [(2,t140092),(4,t140093),(8,t140094)])
theorem t101245_ok : checkTreeNode 12 85 11 [1,6,0,4,0,3,9,5,0,8,2] [] [] t101245 = true := by
  dsimp only [t101245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140091_ok,t140092_ok,t140093_ok,t140094_ok]
  decide +kernel
def t101244 : CertTree := (.branch false t140087 [(2,t140088),(6,t140089),(8,t140090)])
theorem t101244_ok : checkTreeNode 12 85 11 [1,6,0,4,9,3,0,5,0,8,2] [] [] t101244 = true := by
  dsimp only [t101244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140087_ok,t140088_ok,t140089_ok,t140090_ok]
  decide +kernel
def t101243 : CertTree := (.conflictDup 5 7 7 9)
theorem t101243_ok : checkTreeNode 12 85 11 [1,6,0,4,0,3,10,5,8,9,2] [] [] t101243 = true := by
  decide +kernel
def t101242 : CertTree := (.conflictDup 3 6 8 10)
theorem t101242_ok : checkTreeNode 12 85 11 [1,6,0,4,10,3,0,5,8,9,2] [] [] t101242 = true := by
  decide +kernel
def t101241 : CertTree := (.conflictDup 0 3 8 10)
theorem t101241_ok : checkTreeNode 12 85 11 [1,6,10,4,0,3,0,5,8,9,2] [] [] t101241 = true := by
  decide +kernel
def t101240 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t101240_ok : checkTreeNode 12 85 11 [1,6,0,4,0,3,0,5,8,9,2] [10] [] t101240 = true := by
  decide +kernel
def t101239 : CertTree := (.conflictDup 6 8 8 11)
theorem t101239_ok : checkTreeNode 12 85 11 [1,0,0,4,0,3,5,10,6,7,2] [] [] t101239 = true := by
  decide +kernel
def t101238 : CertTree := (.conflictDup 4 6 8 10)
theorem t101238_ok : checkTreeNode 12 85 11 [1,0,0,4,10,3,5,0,6,7,2] [] [] t101238 = true := by
  decide +kernel
def t101237 : CertTree := (.branch false t140083 [(1,t140084),(4,t140085),(7,t140086)])
theorem t101237_ok : checkTreeNode 12 85 11 [1,0,10,4,0,3,5,0,6,7,2] [] [] t101237 = true := by
  dsimp only [t101237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140083_ok,t140084_ok,t140085_ok,t140086_ok]
  decide +kernel
def t101236 : CertTree := (.advance 0 2 t140082)
theorem t101236_ok : checkTreeNode 12 85 11 [1,10,0,4,0,3,5,0,6,7,2] [] [] t101236 = true := by
  dsimp only [t101236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140082_ok]
  decide +kernel
def t101235 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t101235_ok : checkTreeNode 12 85 11 [1,0,0,4,0,3,5,0,6,7,2] [10] [] t101235 = true := by
  decide +kernel
def t101234 : CertTree := (.branch false t140077 [(1,t140078),(4,t140079),(7,t140080),(8,t140081)])
theorem t101234_ok : checkTreeNode 12 85 11 [1,0,6,4,0,3,5,0,0,7,2] [] [] t101234 = true := by
  dsimp only [t101234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140077_ok,t140078_ok,t140079_ok,t140080_ok,t140081_ok]
  decide +kernel
def t101233 : CertTree := (.advance 9 11 t140076)
theorem t101233_ok : checkTreeNode 12 85 11 [1,6,0,4,0,3,5,0,10,9,2] [] [] t101233 = true := by
  dsimp only [t101233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140076_ok]
  decide +kernel
def t101232 : CertTree := (.advance 9 11 t140075)
theorem t101232_ok : checkTreeNode 12 85 11 [1,6,0,4,0,3,5,10,0,9,2] [] [] t101232 = true := by
  dsimp only [t101232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140075_ok]
  decide +kernel
def t101231 : CertTree := (.dual 10004 [(556,p 0x5d72d071683094144a083c718838c2),(277,p 0x174c841c420c24418820c2),(1111,p 0x4a52)] [])
theorem t101231_ok : checkTreeNode 12 85 11 [1,6,0,4,10,3,5,0,0,9,2] [] [] t101231 = true := by
  decide +kernel
def t101230 : CertTree := (.dual 8 [(1,p 0xba6420e21061e3148),(1,p 0xba6420e21061a2948)] [])
theorem t101230_ok : checkTreeNode 12 85 11 [1,6,10,4,0,3,5,0,0,9,2] [] [] t101230 = true := by
  decide +kernel
def t101229 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t101229_ok : checkTreeNode 12 85 11 [1,6,0,4,0,3,5,0,0,9,2] [10] [] t101229 = true := by
  decide +kernel
def t101228 : CertTree := (.branch false t140071 [(2,t140072),(4,t140073),(7,t140074)])
theorem t101228_ok : checkTreeNode 12 85 11 [1,6,0,4,0,3,5,0,9,10,2] [] [] t101228 = true := by
  dsimp only [t101228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140071_ok,t140072_ok,t140073_ok,t140074_ok]
  decide +kernel
def t101227 : CertTree := (.dual 10002 [(153,p 0xb96a48b5205a8e2d462649483c618830c2),(229,p 0xb96a48b5205a8e29462241482c418820c2),(1068,p 0x2e5a922d481e314824418820c2)] [])
theorem t101227_ok : checkTreeNode 12 85 11 [1,6,0,4,0,3,5,10,9,0,2] [] [] t101227 = true := by
  decide +kernel
def t101226 : CertTree := (.dual 10006 [(167,p 0xb96a4972d0716830b4144a083c718838c2),(500,p 0xb96a4972d0714830941442083c718838c2),(3500,p 0x5294)] [])
theorem t101226_ok : checkTreeNode 12 85 11 [1,6,0,4,10,3,5,0,9,0,2] [] [] t101226 = true := by
  decide +kernel
def t101225 : CertTree := (.dual 5 [(1,p 0x172d49264a0e21061e3148)] [])
theorem t101225_ok : checkTreeNode 12 85 11 [1,6,10,4,0,3,5,0,9,0,2] [] [] t101225 = true := by
  decide +kernel
def t101224 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t101224_ok : checkTreeNode 12 85 11 [1,6,0,4,0,3,5,0,9,0,2] [10] [] t101224 = true := by
  decide +kernel
def t101223 : CertTree := (.branch false t140067 [(2,t140068),(4,t140069),(8,t140070)])
theorem t101223_ok : checkTreeNode 12 85 11 [1,6,0,4,0,3,5,9,0,10,2] [] [] t101223 = true := by
  dsimp only [t101223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140067_ok,t140068_ok,t140069_ok,t140070_ok]
  decide +kernel
def t101222 : CertTree := (.dual 10002 [(153,p 0xb96a48b5205a8e2d462649483c618830c2),(229,p 0xb96a48b5205a8e29462241482c418820c2),(1068,p 0x2e5a922d481e314824418820c2)] [])
theorem t101222_ok : checkTreeNode 12 85 11 [1,6,0,4,0,3,5,9,10,0,2] [] [] t101222 = true := by
  decide +kernel
def t101221 : CertTree := (.conflictDup 3 5 6 8)
theorem t101221_ok : checkTreeNode 12 85 11 [1,6,0,4,10,3,5,9,0,0,2] [] [] t101221 = true := by
  decide +kernel
def t101220 : CertTree := (.conflictDup 2 4 6 8)
theorem t101220_ok : checkTreeNode 12 85 11 [1,6,10,4,0,3,5,9,0,0,2] [] [] t101220 = true := by
  decide +kernel
def t101219 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t101219_ok : checkTreeNode 12 85 11 [1,6,0,4,0,3,5,9,0,0,2] [10] [] t101219 = true := by
  decide +kernel
def t101218 : CertTree := (.branch false t140062 [(1,t140063),(4,t140064),(7,t140065),(8,t140066)])
theorem t101218_ok : checkTreeNode 12 85 11 [1,0,5,4,0,3,7,0,0,6,2] [] [] t101218 = true := by
  dsimp only [t101218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140062_ok,t140063_ok,t140064_ok,t140065_ok,t140066_ok]
  decide +kernel
def t63284 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t63284_ok : checkTreeNode 12 85 10 [1,0,7,4,0,3,0,5,9,6,2] [] [] t63284 = true := by
  decide +kernel
def t63283 : CertTree := (.branch false t101251 [(1,t101252),(4,t101253),(8,t101254)])
theorem t63283_ok : checkTreeNode 12 85 10 [1,0,7,4,0,3,9,5,0,6,2] [] [] t63283 = true := by
  dsimp only [t63283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101251_ok,t101252_ok,t101253_ok,t101254_ok]
  decide +kernel
def t63282 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t63282_ok : checkTreeNode 12 85 10 [1,0,7,4,9,3,0,5,0,6,2] [] [] t63282 = true := by
  decide +kernel
def t63281 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t63281_ok : checkTreeNode 12 85 10 [1,9,7,4,0,3,0,5,0,6,2] [] [] t63281 = true := by
  decide +kernel
def t63280 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t63280_ok : checkTreeNode 12 85 10 [1,0,7,4,0,3,0,5,0,6,2] [9] [] t63280 = true := by
  decide +kernel
def t63279 : CertTree := (.conflictDup 7 9 9 11)
theorem t63279_ok : checkTreeNode 12 85 10 [1,7,0,4,0,3,0,5,6,9,2] [] [] t63279 = true := by
  decide +kernel
def t63278 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t63278_ok : checkTreeNode 12 85 10 [1,7,0,4,0,3,9,5,6,0,2] [] [] t63278 = true := by
  decide +kernel
def t63277 : CertTree := (.branch false t101247 [(2,t101248),(6,t101249),(9,t101250)])
theorem t63277_ok : checkTreeNode 12 85 10 [1,7,0,4,9,3,0,5,6,0,2] [] [] t63277 = true := by
  dsimp only [t63277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101247_ok,t101248_ok,t101249_ok,t101250_ok]
  decide +kernel
def t63276 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t63276_ok : checkTreeNode 12 85 10 [1,7,9,4,0,3,0,5,6,0,2] [] [] t63276 = true := by
  decide +kernel
def t63275 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t63275_ok : checkTreeNode 12 85 10 [1,7,0,4,0,3,0,5,6,0,2] [9] [] t63275 = true := by
  decide +kernel
def t63274 : CertTree := (.advance 9 11 t101246)
theorem t63274_ok : checkTreeNode 12 85 10 [1,6,0,4,0,3,0,5,9,8,2] [] [] t63274 = true := by
  dsimp only [t63274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101246_ok]
  decide +kernel
def t63273 : CertTree := (.advance 9 11 t101245)
theorem t63273_ok : checkTreeNode 12 85 10 [1,6,0,4,0,3,9,5,0,8,2] [] [] t63273 = true := by
  dsimp only [t63273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101245_ok]
  decide +kernel
def t63272 : CertTree := (.advance 9 11 t101244)
theorem t63272_ok : checkTreeNode 12 85 10 [1,6,0,4,9,3,0,5,0,8,2] [] [] t63272 = true := by
  dsimp only [t63272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101244_ok]
  decide +kernel
def t63271 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t63271_ok : checkTreeNode 12 85 10 [1,6,9,4,0,3,0,5,0,8,2] [] [] t63271 = true := by
  decide +kernel
def t63270 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t63270_ok : checkTreeNode 12 85 10 [1,6,0,4,0,3,0,5,0,8,2] [9] [] t63270 = true := by
  decide +kernel
def t63269 : CertTree := (.branch false t101240 [(2,t101241),(4,t101242),(6,t101243)])
theorem t63269_ok : checkTreeNode 12 85 10 [1,6,0,4,0,3,0,5,8,9,2] [] [] t63269 = true := by
  dsimp only [t63269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101240_ok,t101241_ok,t101242_ok,t101243_ok]
  decide +kernel
def t63268 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t63268_ok : checkTreeNode 12 85 10 [1,6,0,4,0,3,9,5,8,0,2] [] [] t63268 = true := by
  decide +kernel
def t63267 : CertTree := (.conflictDup 3 5 7 9)
theorem t63267_ok : checkTreeNode 12 85 10 [1,6,0,4,9,3,0,5,8,0,2] [] [] t63267 = true := by
  decide +kernel
def t63266 : CertTree := (.conflictDup 2 4 7 9)
theorem t63266_ok : checkTreeNode 12 85 10 [1,6,9,4,0,3,0,5,8,0,2] [] [] t63266 = true := by
  decide +kernel
def t63265 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t63265_ok : checkTreeNode 12 85 10 [1,6,0,4,0,3,0,5,8,0,2] [9] [] t63265 = true := by
  decide +kernel
def t63264 : CertTree := (.conflictDup 5 7 9 11)
theorem t63264_ok : checkTreeNode 12 85 10 [1,6,0,4,0,3,8,5,0,9,2] [] [] t63264 = true := by
  decide +kernel
def t63263 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t63263_ok : checkTreeNode 12 85 10 [1,6,0,4,0,3,8,5,9,0,2] [] [] t63263 = true := by
  decide +kernel
def t63262 : CertTree := (.conflictDup 3 5 6 8)
theorem t63262_ok : checkTreeNode 12 85 10 [1,6,0,4,9,3,8,5,0,0,2] [] [] t63262 = true := by
  decide +kernel
def t63261 : CertTree := (.conflictDup 2 4 6 8)
theorem t63261_ok : checkTreeNode 12 85 10 [1,6,9,4,0,3,8,5,0,0,2] [] [] t63261 = true := by
  decide +kernel
def t63260 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t63260_ok : checkTreeNode 12 85 10 [1,6,0,4,0,3,8,5,0,0,2] [9] [] t63260 = true := by
  decide +kernel
def t63259 : CertTree := (.branch false t101235 [(1,t101236),(2,t101237),(4,t101238),(7,t101239)])
theorem t63259_ok : checkTreeNode 12 85 10 [1,0,0,4,0,3,5,0,6,7,2] [] [] t63259 = true := by
  dsimp only [t63259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101235_ok,t101236_ok,t101237_ok,t101238_ok,t101239_ok]
  decide +kernel
def t63258 : CertTree := (.advance 2 4 t101234)
theorem t63258_ok : checkTreeNode 12 85 10 [1,0,6,4,0,3,5,0,0,7,2] [] [] t63258 = true := by
  dsimp only [t63258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101234_ok]
  decide +kernel
def t63257 : CertTree := (.branch false t101229 [(2,t101230),(4,t101231),(7,t101232),(8,t101233)])
theorem t63257_ok : checkTreeNode 12 85 10 [1,6,0,4,0,3,5,0,0,9,2] [] [] t63257 = true := by
  dsimp only [t63257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101229_ok,t101230_ok,t101231_ok,t101232_ok,t101233_ok]
  decide +kernel
def t63256 : CertTree := (.branch false t101224 [(2,t101225),(4,t101226),(7,t101227),(9,t101228)])
theorem t63256_ok : checkTreeNode 12 85 10 [1,6,0,4,0,3,5,0,9,0,2] [] [] t63256 = true := by
  dsimp only [t63256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101224_ok,t101225_ok,t101226_ok,t101227_ok,t101228_ok]
  decide +kernel
def t63255 : CertTree := (.branch false t101219 [(2,t101220),(4,t101221),(8,t101222),(9,t101223)])
theorem t63255_ok : checkTreeNode 12 85 10 [1,6,0,4,0,3,5,9,0,0,2] [] [] t63255 = true := by
  dsimp only [t63255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101219_ok,t101220_ok,t101221_ok,t101222_ok,t101223_ok]
  decide +kernel
def t63254 : CertTree := (.dual 40 [(2,p 0x175d72d071683094144a083c718838c2),(1,p 0x5d74c841c420c24418820c2),(4,p 0x174c842018c6),(4,p 0x2e4a52)] [])
theorem t63254_ok : checkTreeNode 12 85 10 [1,6,0,4,9,3,5,0,0,0,2] [] [] t63254 = true := by
  decide +kernel
def t63253 : CertTree := (.dual 10 [(2,p 0x2eba6420e21061e3148),(1,p 0xba64210)] [])
theorem t63253_ok : checkTreeNode 12 85 10 [1,6,9,4,0,3,5,0,0,0,2] [] [] t63253 = true := by
  decide +kernel
def t63252 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t63252_ok : checkTreeNode 12 85 10 [1,6,0,4,0,3,5,0,0,0,2] [9] [] t63252 = true := by
  decide +kernel
def t63251 : CertTree := (.advance 5 7 t101218)
theorem t63251_ok : checkTreeNode 12 85 10 [1,0,5,4,0,3,7,0,0,6,2] [] [] t63251 = true := by
  dsimp only [t63251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101218_ok]
  decide +kernel
def t33777 : CertTree := (.branch false t63280 [(1,t63281),(4,t63282),(6,t63283),(8,t63284)])
theorem t33777_ok : checkTreeNode 12 85 9 [1,0,7,4,0,3,0,5,0,6,2] [] [] t33777 = true := by
  dsimp only [t33777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63280_ok,t63281_ok,t63282_ok,t63283_ok,t63284_ok]
  decide +kernel
def t33776 : CertTree := (.branch false t63275 [(2,t63276),(4,t63277),(6,t63278),(9,t63279)])
theorem t33776_ok : checkTreeNode 12 85 9 [1,7,0,4,0,3,0,5,6,0,2] [] [] t33776 = true := by
  dsimp only [t33776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63275_ok,t63276_ok,t63277_ok,t63278_ok,t63279_ok]
  decide +kernel
def t33775 : CertTree := (.dual 10000 [(263,p 0x1724e62241481ca3162882),(1316,p 0x1120e61a314814a3122082),(1316,p 0x39ce)] [])
theorem t33775_ok : checkTreeNode 12 85 9 [1,0,6,4,0,3,0,5,8,7,2] [] [] t33775 = true := by
  decide +kernel
def t33774 : CertTree := (.dual 40 [(1,p 0x5cb4a05a4e2d2622414820a31a3082),(4,p 0x2e5a5025271e314814a3122082),(3,p 0xa1082)] [])
theorem t33774_ok : checkTreeNode 12 85 9 [1,0,6,4,0,3,8,5,0,7,2] [] [] t33774 = true := by
  decide +kernel
def t33773 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t33773_ok : checkTreeNode 12 85 9 [1,0,6,4,8,3,0,5,0,7,2] [] [] t33773 = true := by
  decide +kernel
def t33772 : CertTree := (.conflictDup 0 2 9 11)
theorem t33772_ok : checkTreeNode 12 85 9 [1,8,6,4,0,3,0,5,0,7,2] [] [] t33772 = true := by
  decide +kernel
def t33771 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t33771_ok : checkTreeNode 12 85 9 [1,0,6,4,0,3,0,5,0,7,2] [8] [] t33771 = true := by
  decide +kernel
def t33770 : CertTree := (.branch false t63270 [(2,t63271),(4,t63272),(6,t63273),(8,t63274)])
theorem t33770_ok : checkTreeNode 12 85 9 [1,6,0,4,0,3,0,5,0,8,2] [] [] t33770 = true := by
  dsimp only [t33770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63270_ok,t63271_ok,t63272_ok,t63273_ok,t63274_ok]
  decide +kernel
def t33769 : CertTree := (.branch false t63265 [(2,t63266),(4,t63267),(6,t63268),(9,t63269)])
theorem t33769_ok : checkTreeNode 12 85 9 [1,6,0,4,0,3,0,5,8,0,2] [] [] t33769 = true := by
  dsimp only [t33769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63265_ok,t63266_ok,t63267_ok,t63268_ok,t63269_ok]
  decide +kernel
def t33768 : CertTree := (.branch false t63260 [(2,t63261),(4,t63262),(8,t63263),(9,t63264)])
theorem t33768_ok : checkTreeNode 12 85 9 [1,6,0,4,0,3,8,5,0,0,2] [] [] t33768 = true := by
  dsimp only [t33768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63260_ok,t63261_ok,t63262_ok,t63263_ok,t63264_ok]
  decide +kernel
def t33767 : CertTree := (.dual 9998 [(714,p 0x175cb4a0a92730939441c834618830c2),(119,p 0x175cb4a0992730839441c834618830c2),(238,p 0x5c94a439ce),(1667,p 0x2e4a52),(238,p 0x5a94)] [])
theorem t33767_ok : checkTreeNode 12 85 9 [1,6,0,4,8,3,0,5,0,0,2] [] [] t33767 = true := by
  decide +kernel
def t33766 : CertTree := (.dual 16 [(1,p 0x5d72d282241cc3462903146),(1,p 0x2eb92941120e61a3148),(1,p 0x2eb92941120e61a2948),(1,p 0x2e992941120e61a2948)] [])
theorem t33766_ok : checkTreeNode 12 85 9 [1,6,8,4,0,3,0,5,0,0,2] [] [] t33766 = true := by
  decide +kernel
def t33765 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t33765_ok : checkTreeNode 12 85 9 [1,6,0,4,0,3,0,5,0,0,2] [8] [] t33765 = true := by
  decide +kernel
def t33764 : CertTree := (.advance 9 11 t63259)
theorem t33764_ok : checkTreeNode 12 85 9 [1,0,0,4,0,3,5,0,6,7,2] [] [] t33764 = true := by
  dsimp only [t33764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63259_ok]
  decide +kernel
def t33763 : CertTree := (.advance 9 11 t63258)
theorem t33763_ok : checkTreeNode 12 85 9 [1,0,6,4,0,3,5,0,0,7,2] [] [] t33763 = true := by
  dsimp only [t33763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63258_ok]
  decide +kernel
def t33762 : CertTree := (.branch false t63252 [(2,t63253),(4,t63254),(7,t63255),(8,t63256),(9,t63257)])
theorem t33762_ok : checkTreeNode 12 85 9 [1,6,0,4,0,3,5,0,0,0,2] [] [] t33762 = true := by
  dsimp only [t33762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63252_ok,t63253_ok,t63254_ok,t63255_ok,t63256_ok,t63257_ok]
  decide +kernel
def t33761 : CertTree := (.advance 2 4 t63251)
theorem t33761_ok : checkTreeNode 12 85 9 [1,0,5,4,0,3,7,0,0,6,2] [] [] t33761 = true := by
  dsimp only [t33761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63251_ok]
  decide +kernel
def t17016 : CertTree := (.dual 10000 [(417,p 0x2649cc3c62905922082),(416,p 0x2641cc3c62905922082),(417,p 0x2641cc3462904922082),(833,p 0x2239cc34629048a1082),(417,p 0xa1082)] [])
theorem t17016_ok : checkTreeNode 12 85 8 [1,0,0,4,0,3,0,5,7,6,2] [] [] t17016 = true := by
  decide +kernel
def t17015 : CertTree := (.dual 9998 [(333,p 0xb96940b49c5a4c44829079a3082),(500,p 0xb96940b49c5a4c4482906922082),(834,p 0x48a1082),(1000,p 0xa1082)] [])
theorem t17015_ok : checkTreeNode 12 85 8 [1,0,0,4,0,3,7,5,0,6,2] [] [] t17015 = true := by
  decide +kernel
def t17014 : CertTree := (.dual 3333 [(22,p 0xb9694172ce612728939069a3082),(241,p 0xb96941724e610728839069a3082),(88,p 0xb92940739c48a1082),(263,p 0x25290a1082)] [])
theorem t17014_ok : checkTreeNode 12 85 8 [1,0,0,4,7,3,0,5,0,6,2] [] [] t17014 = true := by
  decide +kernel
def t17013 : CertTree := (.advance 9 11 t33777)
theorem t17013_ok : checkTreeNode 12 85 8 [1,0,7,4,0,3,0,5,0,6,2] [] [] t17013 = true := by
  dsimp only [t17013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33777_ok]
  decide +kernel
def t17012 : CertTree := (.conflictDup 0 2 9 11)
theorem t17012_ok : checkTreeNode 12 85 8 [1,7,0,4,0,3,0,5,0,6,2] [] [] t17012 = true := by
  decide +kernel
def t17011 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t17011_ok : checkTreeNode 12 85 8 [1,0,0,4,0,3,0,5,0,6,2] [7] [] t17011 = true := by
  decide +kernel
def t17010 : CertTree := (.dual 10000 [(417,p 0x2649cc3c62905922082),(416,p 0x2641cc3c62905922082),(417,p 0x2641cc3462904922082),(833,p 0x2239cc34629048a1082),(417,p 0xa1082)] [])
theorem t17010_ok : checkTreeNode 12 85 8 [1,0,0,4,0,3,0,5,6,7,2] [] [] t17010 = true := by
  decide +kernel
def t17009 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t17009_ok : checkTreeNode 12 85 8 [1,0,0,4,0,3,7,5,6,0,2] [] [] t17009 = true := by
  decide +kernel
def t17008 : CertTree := (.conflictDup 3 5 7 9)
theorem t17008_ok : checkTreeNode 12 85 8 [1,0,0,4,7,3,0,5,6,0,2] [] [] t17008 = true := by
  decide +kernel
def t17007 : CertTree := (.conflictDup 2 4 7 9)
theorem t17007_ok : checkTreeNode 12 85 8 [1,0,7,4,0,3,0,5,6,0,2] [] [] t17007 = true := by
  decide +kernel
def t17006 : CertTree := (.advance 0 2 t33776)
theorem t17006_ok : checkTreeNode 12 85 8 [1,7,0,4,0,3,0,5,6,0,2] [] [] t17006 = true := by
  dsimp only [t17006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33776_ok]
  decide +kernel
def t17005 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc4472906962882),(1,p 0x2e5a922d482641cc3c62905922082),(2,p 0x2e5a922d482241cc3c62904922082),(3,p 0x172d492239cc34529038e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t17005_ok : checkTreeNode 12 85 8 [1,0,0,4,0,3,0,5,6,0,2] [7] [] t17005 = true := by
  decide +kernel
def t17004 : CertTree := (.branch false t33771 [(1,t33772),(4,t33773),(6,t33774),(8,t33775)])
theorem t17004_ok : checkTreeNode 12 85 8 [1,0,6,4,0,3,0,5,0,7,2] [] [] t17004 = true := by
  dsimp only [t17004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33771_ok,t33772_ok,t33773_ok,t33774_ok,t33775_ok]
  decide +kernel
def t17003 : CertTree := (.dual 6 [(1,p 0x172d4916a41320e61e314814a3122082)] [])
theorem t17003_ok : checkTreeNode 12 85 8 [1,0,6,4,0,3,0,5,7,0,2] [] [] t17003 = true := by
  decide +kernel
def t17002 : CertTree := (.conflictDup 2 4 5 7)
theorem t17002_ok : checkTreeNode 12 85 8 [1,0,6,4,0,3,7,5,0,0,2] [] [] t17002 = true := by
  decide +kernel
def t17001 : CertTree := (.conflictDup 2 4 4 6)
theorem t17001_ok : checkTreeNode 12 85 8 [1,0,6,4,7,3,0,5,0,0,2] [] [] t17001 = true := by
  decide +kernel
def t17000 : CertTree := (.dual 10001 [(1667,p 0x5d725282241cc3462902946),(833,p 0xbae4a50448398314a)] [])
theorem t17000_ok : checkTreeNode 12 85 8 [1,7,6,4,0,3,0,5,0,0,2] [] [] t17000 = true := by
  decide +kernel
def t16999 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394818a3162882),(1,p 0x2eb96941320e61e314814a3122082),(2,p 0x175cb4a0890730f18a4122082),(3,p 0x5cb4a488e730d14a40e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t16999_ok : checkTreeNode 12 85 8 [1,0,6,4,0,3,0,5,0,0,2] [7] [] t16999 = true := by
  decide +kernel
def t16998 : CertTree := (.branch false t33765 [(2,t33766),(4,t33767),(6,t33768),(8,t33769),(9,t33770)])
theorem t16998_ok : checkTreeNode 12 85 8 [1,6,0,4,0,3,0,5,0,0,2] [] [] t16998 = true := by
  dsimp only [t16998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33765_ok,t33766_ok,t33767_ok,t33768_ok,t33769_ok,t33770_ok]
  decide +kernel
def t16997 : CertTree := (.advance 5 7 t33764)
theorem t16997_ok : checkTreeNode 12 85 8 [1,0,0,4,0,3,5,0,6,7,2] [] [] t16997 = true := by
  dsimp only [t16997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33764_ok]
  decide +kernel
def t16996 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t16996_ok : checkTreeNode 12 85 8 [1,0,0,4,0,3,5,7,6,0,2] [] [] t16996 = true := by
  decide +kernel
def t16995 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t16995_ok : checkTreeNode 12 85 8 [1,0,0,4,7,3,5,0,6,0,2] [] [] t16995 = true := by
  decide +kernel
def t16994 : CertTree := (.dual 10002 [(1087,p 0x172d492e4a0e25061e394818a3122082),(435,p 0x5cb524990838d14a4122082),(435,p 0x172d490a1082)] [])
theorem t16994_ok : checkTreeNode 12 85 8 [1,0,7,4,0,3,5,0,6,0,2] [] [] t16994 = true := by
  decide +kernel
def t16993 : CertTree := (.conflictDup 0 2 5 7)
theorem t16993_ok : checkTreeNode 12 85 8 [1,7,0,4,0,3,5,0,6,0,2] [] [] t16993 = true := by
  decide +kernel
def t16992 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t16992_ok : checkTreeNode 12 85 8 [1,0,0,4,0,3,5,0,6,0,2] [7] [] t16992 = true := by
  decide +kernel
def t16991 : CertTree := (.advance 5 7 t33763)
theorem t16991_ok : checkTreeNode 12 85 8 [1,0,6,4,0,3,5,0,0,7,2] [] [] t16991 = true := by
  dsimp only [t16991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33763_ok]
  decide +kernel
def t16990 : CertTree := (.dual 10002 [(1087,p 0x172d492e4a0e25061e394818a3122082),(435,p 0x5cb524990838d14a4122082),(435,p 0x172d490a1082)] [])
theorem t16990_ok : checkTreeNode 12 85 8 [1,0,6,4,0,3,5,0,7,0,2] [] [] t16990 = true := by
  decide +kernel
def t16989 : CertTree := (.dual 10002 [(179,p 0x175cb4a05a4e2d2622414820a31a3082),(892,p 0x175cb4a04a4e25261e394818a3122082),(715,p 0x1725290e1882)] [])
theorem t16989_ok : checkTreeNode 12 85 8 [1,0,6,4,0,3,5,7,0,0,2] [] [] t16989 = true := by
  decide +kernel
def t16988 : CertTree := (.conflictDup 2 4 4 6)
theorem t16988_ok : checkTreeNode 12 85 8 [1,0,6,4,7,3,5,0,0,0,2] [] [] t16988 = true := by
  decide +kernel
def t16987 : CertTree := (.conflictDup 0 2 5 7)
theorem t16987_ok : checkTreeNode 12 85 8 [1,7,6,4,0,3,5,0,0,0,2] [] [] t16987 = true := by
  decide +kernel
def t16986 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394818a3162882),(1,p 0x2ebae4a0e21061e314814a3122082),(2,p 0x175d7210710830f18a4122082),(3,p 0xbae890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t16986_ok : checkTreeNode 12 85 8 [1,0,6,4,0,3,5,0,0,0,2] [7] [] t16986 = true := by
  decide +kernel
def t16985 : CertTree := (.advance 5 7 t33762)
theorem t16985_ok : checkTreeNode 12 85 8 [1,6,0,4,0,3,5,0,0,0,2] [] [] t16985 = true := by
  dsimp only [t16985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33762_ok]
  decide +kernel
def t16984 : CertTree := (.dual 10003 [(1429,p 0x5d320e61e314818a3122082),(714,p 0xf1ce60a1082)] [])
theorem t16984_ok : checkTreeNode 12 85 8 [1,0,5,4,0,3,0,0,7,6,2] [] [] t16984 = true := by
  decide +kernel
def t16983 : CertTree := (.dual 10002 [(1111,p 0xb96941320e61e314818a3122082),(278,p 0xb92941120e61a314814a3122082),(278,p 0x5c94a0890730d14a4122082),(1111,p 0x39ce)] [])
theorem t16983_ok : checkTreeNode 12 85 8 [1,0,5,4,0,3,0,7,0,6,2] [] [] t16983 = true := by
  decide +kernel
def t16982 : CertTree := (.advance 9 11 t33761)
theorem t16982_ok : checkTreeNode 12 85 8 [1,0,5,4,0,3,7,0,0,6,2] [] [] t16982 = true := by
  dsimp only [t16982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33761_ok]
  decide +kernel
def t16981 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t16981_ok : checkTreeNode 12 85 8 [1,0,5,4,7,3,0,0,0,6,2] [] [] t16981 = true := by
  decide +kernel
def t16980 : CertTree := (.conflictDup 0 2 9 11)
theorem t16980_ok : checkTreeNode 12 85 8 [1,7,5,4,0,3,0,0,0,6,2] [] [] t16980 = true := by
  decide +kernel
def t16979 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t16979_ok : checkTreeNode 12 85 8 [1,0,5,4,0,3,0,0,0,6,2] [7] [] t16979 = true := by
  decide +kernel
def t7891 : CertTree := (.branch false t17011 [(1,t17012),(2,t17013),(4,t17014),(6,t17015),(8,t17016)])
theorem t7891_ok : checkTreeNode 12 85 7 [1,0,0,4,0,3,0,5,0,6,2] [] [] t7891 = true := by
  dsimp only [t7891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17011_ok,t17012_ok,t17013_ok,t17014_ok,t17015_ok,t17016_ok]
  decide +kernel
def t7890 : CertTree := (.branch false t17005 [(1,t17006),(2,t17007),(4,t17008),(6,t17009),(9,t17010)])
theorem t7890_ok : checkTreeNode 12 85 7 [1,0,0,4,0,3,0,5,6,0,2] [] [] t7890 = true := by
  dsimp only [t7890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17005_ok,t17006_ok,t17007_ok,t17008_ok,t17009_ok,t17010_ok]
  decide +kernel
def t7889 : CertTree := (.dual 9998 [(833,p 0x2eb96940b49c5a4c4482906962882),(834,p 0xb52848a1082)] [])
theorem t7889_ok : checkTreeNode 12 85 7 [1,0,0,4,0,3,6,5,0,0,2] [] [] t7889 = true := by
  decide +kernel
def t7888 : CertTree := (.dual 10000 [(278,p 0x2eb96941324e610728839069a3082),(555,p 0x2eb96941324e61072873906922082),(278,p 0x2eb96941320e61072873906922082),(93,p 0x5d725280a1082),(1018,p 0x1725290a1082)] [])
theorem t7888_ok : checkTreeNode 12 85 7 [1,0,0,4,6,3,0,5,0,0,2] [] [] t7888 = true := by
  decide +kernel
def t7887 : CertTree := (.branch false t16999 [(1,t17000),(4,t17001),(6,t17002),(8,t17003),(9,t17004)])
theorem t7887_ok : checkTreeNode 12 85 7 [1,0,6,4,0,3,0,5,0,0,2] [] [] t7887 = true := by
  dsimp only [t7887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16999_ok,t17000_ok,t17001_ok,t17002_ok,t17003_ok,t17004_ok]
  decide +kernel
def t7886 : CertTree := (.advance 0 2 t16998)
theorem t7886_ok : checkTreeNode 12 85 7 [1,6,0,4,0,3,0,5,0,0,2] [] [] t7886 = true := by
  dsimp only [t7886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16998_ok]
  decide +kernel
def t7885 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc4472906962882),(1,p 0x5d72d282641cc3c62905922082),(2,p 0x5d72d282241cc3c62904922082),(3,p 0x172d292239cc34529038e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t7885_ok : checkTreeNode 12 85 7 [1,0,0,4,0,3,0,5,0,0,2] [6] [] t7885 = true := by
  decide +kernel
def t7884 : CertTree := (.conflictDup 5 7 9 11)
theorem t7884_ok : checkTreeNode 12 85 7 [1,0,0,4,0,3,5,0,0,6,2] [] [] t7884 = true := by
  decide +kernel
def t7883 : CertTree := (.branch false t16992 [(1,t16993),(2,t16994),(4,t16995),(7,t16996),(9,t16997)])
theorem t7883_ok : checkTreeNode 12 85 7 [1,0,0,4,0,3,5,0,6,0,2] [] [] t7883 = true := by
  dsimp only [t7883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16992_ok,t16993_ok,t16994_ok,t16995_ok,t16996_ok,t16997_ok]
  decide +kernel
def t7882 : CertTree := (.dual 9998 [(833,p 0x2eb96940b49c5a4c4482906962882),(834,p 0xb52848a1082)] [])
theorem t7882_ok : checkTreeNode 12 85 7 [1,0,0,4,0,3,5,6,0,0,2] [] [] t7882 = true := by
  decide +kernel
def t7881 : CertTree := (.dual 9998 [(294,p 0x2ebae5a0e290614828841079a3082),(294,p 0x175d7290712830941469a3082),(294,p 0x5d74c841c38e1882),(294,p 0x175c942038e1882),(883,p 0x174c842038a1082),(882,p 0x5294)] [])
theorem t7881_ok : checkTreeNode 12 85 7 [1,0,0,4,6,3,5,0,0,0,2] [] [] t7881 = true := by
  decide +kernel
def t7880 : CertTree := (.branch false t16986 [(1,t16987),(4,t16988),(7,t16989),(8,t16990),(9,t16991)])
theorem t7880_ok : checkTreeNode 12 85 7 [1,0,6,4,0,3,5,0,0,0,2] [] [] t7880 = true := by
  dsimp only [t7880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16986_ok,t16987_ok,t16988_ok,t16989_ok,t16990_ok,t16991_ok]
  decide +kernel
def t7879 : CertTree := (.advance 0 2 t16985)
theorem t7879_ok : checkTreeNode 12 85 7 [1,6,0,4,0,3,5,0,0,0,2] [] [] t7879 = true := by
  dsimp only [t7879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16985_ok]
  decide +kernel
def t7878 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c4472906962882),(1,p 0x5d75c941c420c3c62905922082),(2,p 0x5d75c841c420c3c62904922082),(3,p 0x2eba2420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t7878_ok : checkTreeNode 12 85 7 [1,0,0,4,0,3,5,0,0,0,2] [6] [] t7878 = true := by
  decide +kernel
def t7877 : CertTree := (.branch false t16979 [(1,t16980),(4,t16981),(6,t16982),(7,t16983),(8,t16984)])
theorem t7877_ok : checkTreeNode 12 85 7 [1,0,5,4,0,3,0,0,0,6,2] [] [] t7877 = true := by
  dsimp only [t7877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16979_ok,t16980_ok,t16981_ok,t16982_ok,t16983_ok,t16984_ok]
  decide +kernel
def t7876 : CertTree := (.dual 16 [(1,p 0x2e5a925d324e61e394818a3122082),(1,p 0x2e5a925d320e61e314818a3122082),(1,p 0x5cb52489e39cc14a50e1882)] [])
theorem t7876_ok : checkTreeNode 12 85 7 [1,0,5,4,0,3,0,0,6,0,2] [] [] t7876 = true := by
  decide +kernel
def t7875 : CertTree := (.dual 10003 [(1429,p 0x2eb96941320e61e314818a3122082),(714,p 0x16a50f1ce60a1082)] [])
theorem t7875_ok : checkTreeNode 12 85 7 [1,0,5,4,0,3,0,6,0,0,2] [] [] t7875 = true := by
  decide +kernel
def t7874 : CertTree := (.conflictDup 2 4 5 7)
theorem t7874_ok : checkTreeNode 12 85 7 [1,0,5,4,0,3,6,0,0,0,2] [] [] t7874 = true := by
  decide +kernel
def t7873 : CertTree := (.conflictDup 2 4 4 6)
theorem t7873_ok : checkTreeNode 12 85 7 [1,0,5,4,6,3,0,0,0,0,2] [] [] t7873 = true := by
  decide +kernel
def t7872 : CertTree := (.dual 10002 [(55,p 0x2ebaeb9273111ca40c51862883142),(164,p 0x2ebaeb9273111ca40c51852882942),(54,p 0x2ebae990731118a40c51852882942),(765,p 0xbaeba641cc3c62902946),(55,p 0xbaeaa241cc3c62902946),(492,p 0x5d74511ce61a2948),(328,p 0x174d13c7398294a),(218,p 0x5a9444739c294a)] [])
theorem t7872_ok : checkTreeNode 12 85 7 [1,6,5,4,0,3,0,0,0,0,2] [] [] t7872 = true := by
  decide +kernel
def t7871 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394818a3162882),(1,p 0x5d75d320e61e314814a3122082),(2,p 0x2ebae890730f18a4122082),(3,p 0x2eba288e730d14a40e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t7871_ok : checkTreeNode 12 85 7 [1,0,5,4,0,3,0,0,0,0,2] [6] [] t7871 = true := by
  decide +kernel
def t3024 : CertTree := (.branch false t7885 [(1,t7886),(2,t7887),(4,t7888),(6,t7889),(8,t7890),(9,t7891)])
theorem t3024_ok : checkTreeNode 12 85 6 [1,0,0,4,0,3,0,5,0,0,2] [] [] t3024 = true := by
  dsimp only [t3024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7885_ok,t7886_ok,t7887_ok,t7888_ok,t7889_ok,t7890_ok,t7891_ok]
  decide +kernel
def t3023 : CertTree := (.branch false t7878 [(1,t7879),(2,t7880),(4,t7881),(7,t7882),(8,t7883),(9,t7884)])
theorem t3023_ok : checkTreeNode 12 85 6 [1,0,0,4,0,3,5,0,0,0,2] [] [] t3023 = true := by
  dsimp only [t3023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7878_ok,t7879_ok,t7880_ok,t7881_ok,t7882_ok,t7883_ok,t7884_ok]
  decide +kernel
def t3022 : CertTree := (.dual 9999 [(279,p 0x5d75d728e612728939079e3882),(199,p 0x5d75d724e610728839069a3082),(20,p 0x5d75d324e610728839069a3082),(199,p 0x5d75d324e61072873906962882),(598,p 0x5d744739c48a1082),(836,p 0x5d321080a1082)] [])
theorem t3022_ok : checkTreeNode 12 85 6 [1,0,0,4,5,3,0,0,0,0,2] [] [] t3022 = true := by
  decide +kernel
def t3021 : CertTree := (.branch false t7871 [(1,t7872),(4,t7873),(6,t7874),(7,t7875),(8,t7876),(9,t7877)])
theorem t3021_ok : checkTreeNode 12 85 6 [1,0,5,4,0,3,0,0,0,0,2] [] [] t3021 = true := by
  dsimp only [t3021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7871_ok,t7872_ok,t7873_ok,t7874_ok,t7875_ok,t7876_ok,t7877_ok]
  decide +kernel
end Pure12L85
