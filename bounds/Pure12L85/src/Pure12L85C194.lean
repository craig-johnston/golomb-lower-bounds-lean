import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t188943 : CertTree := (.conflictDup 5 8 8 11)
theorem t188943_ok : checkTreeNode 12 85 14 [1,10,5,9,0,2,6,12,13,4,3] [] [] t188943 = true := by
  decide +kernel
def t188942 : CertTree := (.conflictDup 1 3 4 6)
theorem t188942_ok : checkTreeNode 12 85 14 [1,10,5,9,13,2,6,12,0,4,3] [] [] t188942 = true := by
  decide +kernel
def t188941 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t188941_ok : checkTreeNode 12 85 14 [1,10,5,9,0,2,6,12,0,4,3] [13] [] t188941 = true := by
  decide +kernel
def t188940 : CertTree := (.conflictDup 4 7 8 11)
theorem t188940_ok : checkTreeNode 12 85 14 [1,10,5,0,6,2,12,9,13,4,3] [] [] t188940 = true := by
  decide +kernel
def t188939 : CertTree := (.conflictDup 3 6 6 8)
theorem t188939_ok : checkTreeNode 12 85 14 [1,10,5,13,6,2,12,9,0,4,3] [] [] t188939 = true := by
  decide +kernel
def t188938 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188938_ok : checkTreeNode 12 85 14 [1,10,5,0,6,2,12,9,0,4,3] [13] [] t188938 = true := by
  decide +kernel
def t188937 : CertTree := (.conflictDup 0 3 5 7)
theorem t188937_ok : checkTreeNode 12 85 14 [1,9,5,0,6,2,13,11,12,4,3] [] [] t188937 = true := by
  decide +kernel
def t188936 : CertTree := (.conflictDup 3 5 8 11)
theorem t188936_ok : checkTreeNode 12 85 14 [1,9,5,13,6,2,0,11,12,4,3] [] [] t188936 = true := by
  decide +kernel
def t188935 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188935_ok : checkTreeNode 12 85 14 [1,9,5,0,6,2,0,11,12,4,3] [13] [] t188935 = true := by
  decide +kernel
def t162255 : CertTree := (.conflictDup 0 3 8 10)
theorem t162255_ok : checkTreeNode 12 85 13 [1,10,5,9,0,2,6,0,12,4,3] [] [] t162255 = true := by
  decide +kernel
def t162254 : CertTree := (.branch false t188941 [(4,t188942),(8,t188943)])
theorem t162254_ok : checkTreeNode 12 85 13 [1,10,5,9,0,2,6,12,0,4,3] [] [] t162254 = true := by
  dsimp only [t162254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188941_ok,t188942_ok,t188943_ok]
  decide +kernel
def t162253 : CertTree := (.conflictDup 2 4 4 6)
theorem t162253_ok : checkTreeNode 12 85 13 [1,10,5,9,12,2,6,0,0,4,3] [] [] t162253 = true := by
  decide +kernel
def t162252 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t162252_ok : checkTreeNode 12 85 13 [1,10,5,9,0,2,6,0,0,4,3] [12] [] t162252 = true := by
  decide +kernel
def t162251 : CertTree := (.conflictDup 0 3 8 10)
theorem t162251_ok : checkTreeNode 12 85 13 [1,10,5,0,6,2,0,9,12,4,3] [] [] t162251 = true := by
  decide +kernel
def t162250 : CertTree := (.branch false t188938 [(3,t188939),(8,t188940)])
theorem t162250_ok : checkTreeNode 12 85 13 [1,10,5,0,6,2,12,9,0,4,3] [] [] t162250 = true := by
  dsimp only [t162250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188938_ok,t188939_ok,t188940_ok]
  decide +kernel
def t162249 : CertTree := (.dual 9 [(1,p 0x5cb4a0992730839439c8)] [])
theorem t162249_ok : checkTreeNode 12 85 13 [1,10,5,12,6,2,0,9,0,4,3] [] [] t162249 = true := by
  decide +kernel
def t162248 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t162248_ok : checkTreeNode 12 85 13 [1,10,5,0,6,2,0,9,0,4,3] [12] [] t162248 = true := by
  decide +kernel
def t162247 : CertTree := (.branch false t188935 [(3,t188936),(6,t188937)])
theorem t162247_ok : checkTreeNode 12 85 13 [1,9,5,0,6,2,0,11,12,4,3] [] [] t162247 = true := by
  dsimp only [t162247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188935_ok,t188936_ok,t188937_ok]
  decide +kernel
def t162246 : CertTree := (.conflictDup 1 3 5 7)
theorem t162246_ok : checkTreeNode 12 85 13 [1,9,5,0,6,2,12,11,0,4,3] [] [] t162246 = true := by
  decide +kernel
def t162245 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t162245_ok : checkTreeNode 12 85 13 [1,9,5,12,6,2,0,11,0,4,3] [] [] t162245 = true := by
  decide +kernel
def t162244 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t162244_ok : checkTreeNode 12 85 13 [1,9,5,0,6,2,0,11,0,4,3] [12] [] t162244 = true := by
  decide +kernel
def t162243 : CertTree := (.dual 10000 [(60,p 0x1e39481ca3162882),(181,p 0x1e39481ca3122082),(1205,p 0x1e314814a3122082),(120,p 0xd14a4122082),(121,p 0x14a50e1882)] [])
theorem t162243_ok : checkTreeNode 12 85 13 [1,0,5,6,0,2,8,12,9,4,3] [] [] t162243 = true := by
  decide +kernel
def t162242 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t162242_ok : checkTreeNode 12 85 13 [1,0,5,6,12,2,8,0,9,4,3] [] [] t162242 = true := by
  decide +kernel
def t162241 : CertTree := (.conflictDup 0 2 8 10)
theorem t162241_ok : checkTreeNode 12 85 13 [1,12,5,6,0,2,8,0,9,4,3] [] [] t162241 = true := by
  decide +kernel
def t162240 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t162240_ok : checkTreeNode 12 85 13 [1,0,5,6,0,2,8,0,9,4,3] [12] [] t162240 = true := by
  decide +kernel
def t162239 : CertTree := (.conflictDup 5 8 8 11)
theorem t162239_ok : checkTreeNode 12 85 13 [1,0,5,6,0,2,8,9,12,4,3] [] [] t162239 = true := by
  decide +kernel
def t162238 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t162238_ok : checkTreeNode 12 85 13 [1,0,5,6,12,2,8,9,0,4,3] [] [] t162238 = true := by
  decide +kernel
def t162237 : CertTree := (.conflictDup 1 3 6 8)
theorem t162237_ok : checkTreeNode 12 85 13 [1,12,5,6,0,2,8,9,0,4,3] [] [] t162237 = true := by
  decide +kernel
def t162236 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t162236_ok : checkTreeNode 12 85 13 [1,0,5,6,0,2,8,9,0,4,3] [12] [] t162236 = true := by
  decide +kernel
def t124290 : CertTree := (.conflictDup 0 3 8 10)
theorem t124290_ok : checkTreeNode 12 85 12 [1,9,5,8,0,2,0,6,11,4,3] [] [] t124290 = true := by
  decide +kernel
def t124289 : CertTree := (.conflictDup 2 4 5 7)
theorem t124289_ok : checkTreeNode 12 85 12 [1,9,5,8,0,2,11,6,0,4,3] [] [] t124289 = true := by
  decide +kernel
def t124288 : CertTree := (.conflictDup 2 4 4 6)
theorem t124288_ok : checkTreeNode 12 85 12 [1,9,5,8,11,2,0,6,0,4,3] [] [] t124288 = true := by
  decide +kernel
def t124287 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t124287_ok : checkTreeNode 12 85 12 [1,9,5,8,0,2,0,6,0,4,3] [11] [] t124287 = true := by
  decide +kernel
def t124286 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t124286_ok : checkTreeNode 12 85 12 [1,8,5,0,10,2,0,6,11,4,3] [] [] t124286 = true := by
  decide +kernel
def t124285 : CertTree := (.conflictDup 1 3 5 7)
theorem t124285_ok : checkTreeNode 12 85 12 [1,8,5,0,10,2,11,6,0,4,3] [] [] t124285 = true := by
  decide +kernel
def t124284 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t124284_ok : checkTreeNode 12 85 12 [1,8,5,11,10,2,0,6,0,4,3] [] [] t124284 = true := by
  decide +kernel
def t124283 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t124283_ok : checkTreeNode 12 85 12 [1,8,5,0,10,2,0,6,0,4,3] [11] [] t124283 = true := by
  decide +kernel
def t124282 : CertTree := (.conflictDup 2 4 8 10)
theorem t124282_ok : checkTreeNode 12 85 12 [1,8,5,10,0,2,0,6,11,4,3] [] [] t124282 = true := by
  decide +kernel
def t124281 : CertTree := (.conflictDup 1 3 5 7)
theorem t124281_ok : checkTreeNode 12 85 12 [1,8,5,10,0,2,11,6,0,4,3] [] [] t124281 = true := by
  decide +kernel
def t124280 : CertTree := (.conflictDup 1 3 4 6)
theorem t124280_ok : checkTreeNode 12 85 12 [1,8,5,10,11,2,0,6,0,4,3] [] [] t124280 = true := by
  decide +kernel
def t124279 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t124279_ok : checkTreeNode 12 85 12 [1,8,5,10,0,2,0,6,0,4,3] [11] [] t124279 = true := by
  decide +kernel
def t124278 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t124278_ok : checkTreeNode 12 85 12 [1,0,5,10,0,2,6,11,9,4,3] [] [] t124278 = true := by
  decide +kernel
def t124277 : CertTree := (.conflictDup 4 6 8 10)
theorem t124277_ok : checkTreeNode 12 85 12 [1,0,5,10,11,2,6,0,9,4,3] [] [] t124277 = true := by
  decide +kernel
def t124276 : CertTree := (.conflictDup 1 3 8 11)
theorem t124276_ok : checkTreeNode 12 85 12 [1,11,5,10,0,2,6,0,9,4,3] [] [] t124276 = true := by
  decide +kernel
def t124275 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t124275_ok : checkTreeNode 12 85 12 [1,0,5,10,0,2,6,0,9,4,3] [11] [] t124275 = true := by
  decide +kernel
def t124274 : CertTree := (.conflictDup 5 8 8 11)
theorem t124274_ok : checkTreeNode 12 85 12 [1,0,5,9,0,2,6,10,11,4,3] [] [] t124274 = true := by
  decide +kernel
def t124273 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t124273_ok : checkTreeNode 12 85 12 [1,0,5,9,11,2,6,10,0,4,3] [] [] t124273 = true := by
  decide +kernel
def t124272 : CertTree := (.conflictDup 1 3 6 8)
theorem t124272_ok : checkTreeNode 12 85 12 [1,11,5,9,0,2,6,10,0,4,3] [] [] t124272 = true := by
  decide +kernel
def t124271 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t124271_ok : checkTreeNode 12 85 12 [1,0,5,9,0,2,6,10,0,4,3] [11] [] t124271 = true := by
  decide +kernel
def t124270 : CertTree := (.branch false t162252 [(4,t162253),(7,t162254),(8,t162255)])
theorem t124270_ok : checkTreeNode 12 85 12 [1,10,5,9,0,2,6,0,0,4,3] [] [] t124270 = true := by
  dsimp only [t124270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162252_ok,t162253_ok,t162254_ok,t162255_ok]
  decide +kernel
def t124269 : CertTree := (.conflictDup 5 7 8 10)
theorem t124269_ok : checkTreeNode 12 85 12 [1,0,5,0,6,2,11,10,9,4,3] [] [] t124269 = true := by
  decide +kernel
def t124268 : CertTree := (.conflictDup 2 4 8 11)
theorem t124268_ok : checkTreeNode 12 85 12 [1,0,5,11,6,2,0,10,9,4,3] [] [] t124268 = true := by
  decide +kernel
def t124267 : CertTree := (.conflictDup 1 3 8 11)
theorem t124267_ok : checkTreeNode 12 85 12 [1,11,5,0,6,2,0,10,9,4,3] [] [] t124267 = true := by
  decide +kernel
def t124266 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t124266_ok : checkTreeNode 12 85 12 [1,0,5,0,6,2,0,10,9,4,3] [11] [] t124266 = true := by
  decide +kernel
def t124265 : CertTree := (.conflictDup 4 7 7 9)
theorem t124265_ok : checkTreeNode 12 85 12 [1,0,5,0,6,2,11,9,10,4,3] [] [] t124265 = true := by
  decide +kernel
def t124264 : CertTree := (.conflictDup 3 5 8 11)
theorem t124264_ok : checkTreeNode 12 85 12 [1,0,5,11,6,2,0,9,10,4,3] [] [] t124264 = true := by
  decide +kernel
def t124263 : CertTree := (.conflictDup 0 3 8 11)
theorem t124263_ok : checkTreeNode 12 85 12 [1,11,5,0,6,2,0,9,10,4,3] [] [] t124263 = true := by
  decide +kernel
def t124262 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t124262_ok : checkTreeNode 12 85 12 [1,0,5,0,6,2,0,9,10,4,3] [11] [] t124262 = true := by
  decide +kernel
def t124261 : CertTree := (.branch false t162248 [(3,t162249),(6,t162250),(8,t162251)])
theorem t124261_ok : checkTreeNode 12 85 12 [1,10,5,0,6,2,0,9,0,4,3] [] [] t124261 = true := by
  dsimp only [t124261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162248_ok,t162249_ok,t162250_ok,t162251_ok]
  decide +kernel
def t124260 : CertTree := (.conflictDup 0 3 8 10)
theorem t124260_ok : checkTreeNode 12 85 12 [1,9,5,0,6,2,0,0,11,4,3] [] [] t124260 = true := by
  decide +kernel
def t124259 : CertTree := (.branch false t162244 [(3,t162245),(6,t162246),(8,t162247)])
theorem t124259_ok : checkTreeNode 12 85 12 [1,9,5,0,6,2,0,11,0,4,3] [] [] t124259 = true := by
  dsimp only [t124259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162244_ok,t162245_ok,t162246_ok,t162247_ok]
  decide +kernel
def t124258 : CertTree := (.dual 2 [(1,p 0x5484202108),(1,p 0x84202108)] [])
theorem t124258_ok : checkTreeNode 12 85 12 [1,9,5,0,6,2,11,0,0,4,3] [] [] t124258 = true := by
  decide +kernel
def t124257 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t124257_ok : checkTreeNode 12 85 12 [1,9,5,11,6,2,0,0,0,4,3] [] [] t124257 = true := by
  decide +kernel
def t124256 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t124256_ok : checkTreeNode 12 85 12 [1,9,5,0,6,2,0,0,0,4,3] [11] [] t124256 = true := by
  decide +kernel
def t124255 : CertTree := (.branch false t162240 [(1,t162241),(4,t162242),(7,t162243)])
theorem t124255_ok : checkTreeNode 12 85 12 [1,0,5,6,0,2,8,0,9,4,3] [] [] t124255 = true := by
  dsimp only [t124255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162240_ok,t162241_ok,t162242_ok,t162243_ok]
  decide +kernel
def t124254 : CertTree := (.branch false t162236 [(1,t162237),(4,t162238),(8,t162239)])
theorem t124254_ok : checkTreeNode 12 85 12 [1,0,5,6,0,2,8,9,0,4,3] [] [] t124254 = true := by
  dsimp only [t124254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162236_ok,t162237_ok,t162238_ok,t162239_ok]
  decide +kernel
def t87191 : CertTree := (.conflictDup 5 8 8 11)
theorem t87191_ok : checkTreeNode 12 85 11 [1,0,5,8,0,2,9,6,10,4,3] [] [] t87191 = true := by
  decide +kernel
def t87190 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t87190_ok : checkTreeNode 12 85 11 [1,0,5,8,10,2,9,6,0,4,3] [] [] t87190 = true := by
  decide +kernel
def t87189 : CertTree := (.conflictDup 1 3 6 8)
theorem t87189_ok : checkTreeNode 12 85 11 [1,10,5,8,0,2,9,6,0,4,3] [] [] t87189 = true := by
  decide +kernel
def t87188 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t87188_ok : checkTreeNode 12 85 11 [1,0,5,8,0,2,9,6,0,4,3] [10] [] t87188 = true := by
  decide +kernel
def t87187 : CertTree := (.branch false t124287 [(4,t124288),(6,t124289),(8,t124290)])
theorem t87187_ok : checkTreeNode 12 85 11 [1,9,5,8,0,2,0,6,0,4,3] [] [] t87187 = true := by
  dsimp only [t87187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124287_ok,t124288_ok,t124289_ok,t124290_ok]
  decide +kernel
def t87186 : CertTree := (.conflictDup 0 3 8 10)
theorem t87186_ok : checkTreeNode 12 85 11 [1,8,5,0,0,2,0,6,10,4,3] [] [] t87186 = true := by
  decide +kernel
def t87185 : CertTree := (.dual 2 [(1,p 0xa4a46922106)] [])
theorem t87185_ok : checkTreeNode 12 85 11 [1,8,5,0,0,2,10,6,0,4,3] [] [] t87185 = true := by
  decide +kernel
def t87184 : CertTree := (.branch false t124283 [(3,t124284),(6,t124285),(8,t124286)])
theorem t87184_ok : checkTreeNode 12 85 11 [1,8,5,0,10,2,0,6,0,4,3] [] [] t87184 = true := by
  dsimp only [t87184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124283_ok,t124284_ok,t124285_ok,t124286_ok]
  decide +kernel
def t87183 : CertTree := (.branch false t124279 [(4,t124280),(6,t124281),(8,t124282)])
theorem t87183_ok : checkTreeNode 12 85 11 [1,8,5,10,0,2,0,6,0,4,3] [] [] t87183 = true := by
  dsimp only [t87183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124279_ok,t124280_ok,t124281_ok,t124282_ok]
  decide +kernel
def t87182 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t87182_ok : checkTreeNode 12 85 11 [1,8,5,0,0,2,0,6,0,4,3] [10] [] t87182 = true := by
  decide +kernel
def t87181 : CertTree := (.conflictDup 6 8 8 11)
theorem t87181_ok : checkTreeNode 12 85 11 [1,0,5,0,0,2,6,10,9,4,3] [] [] t87181 = true := by
  decide +kernel
def t87180 : CertTree := (.dual 10006 [(556,p 0x2e5a0e2d0612828f1c831a3082),(1111,p 0x890838910830e1882)] [])
theorem t87180_ok : checkTreeNode 12 85 11 [1,0,5,0,10,2,6,0,9,4,3] [] [] t87180 = true := by
  decide +kernel
def t87179 : CertTree := (.branch false t124275 [(1,t124276),(4,t124277),(7,t124278)])
theorem t87179_ok : checkTreeNode 12 85 11 [1,0,5,10,0,2,6,0,9,4,3] [] [] t87179 = true := by
  dsimp only [t87179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124275_ok,t124276_ok,t124277_ok,t124278_ok]
  decide +kernel
def t87178 : CertTree := (.conflictDup 0 3 8 11)
theorem t87178_ok : checkTreeNode 12 85 11 [1,10,5,0,0,2,6,0,9,4,3] [] [] t87178 = true := by
  decide +kernel
def t87177 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t87177_ok : checkTreeNode 12 85 11 [1,0,5,0,0,2,6,0,9,4,3] [10] [] t87177 = true := by
  decide +kernel
def t87176 : CertTree := (.conflictDup 2 4 8 10)
theorem t87176_ok : checkTreeNode 12 85 11 [1,0,5,9,0,2,6,0,10,4,3] [] [] t87176 = true := by
  decide +kernel
def t87175 : CertTree := (.branch false t124271 [(1,t124272),(4,t124273),(8,t124274)])
theorem t87175_ok : checkTreeNode 12 85 11 [1,0,5,9,0,2,6,10,0,4,3] [] [] t87175 = true := by
  dsimp only [t87175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124271_ok,t124272_ok,t124273_ok,t124274_ok]
  decide +kernel
def t87174 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t87174_ok : checkTreeNode 12 85 11 [1,0,5,9,10,2,6,0,0,4,3] [] [] t87174 = true := by
  decide +kernel
def t87173 : CertTree := (.advance 0 2 t124270)
theorem t87173_ok : checkTreeNode 12 85 11 [1,10,5,9,0,2,6,0,0,4,3] [] [] t87173 = true := by
  dsimp only [t87173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124270_ok]
  decide +kernel
def t87172 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t87172_ok : checkTreeNode 12 85 11 [1,0,5,9,0,2,6,0,0,4,3] [10] [] t87172 = true := by
  decide +kernel
def t87171 : CertTree := (.branch false t124266 [(1,t124267),(3,t124268),(6,t124269)])
theorem t87171_ok : checkTreeNode 12 85 11 [1,0,5,0,6,2,0,10,9,4,3] [] [] t87171 = true := by
  dsimp only [t87171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124266_ok,t124267_ok,t124268_ok,t124269_ok]
  decide +kernel
def t87170 : CertTree := (.dual 100 [(6,p 0x2e5a0e2d0614828f1c831a3082),(3,p 0x10840b10830e1882),(7,p 0x421010840e1882)] [])
theorem t87170_ok : checkTreeNode 12 85 11 [1,0,5,0,6,2,10,0,9,4,3] [] [] t87170 = true := by
  decide +kernel
def t87169 : CertTree := (.conflictDup 3 5 8 11)
theorem t87169_ok : checkTreeNode 12 85 11 [1,0,5,10,6,2,0,0,9,4,3] [] [] t87169 = true := by
  decide +kernel
def t87168 : CertTree := (.conflictDup 0 3 8 11)
theorem t87168_ok : checkTreeNode 12 85 11 [1,10,5,0,6,2,0,0,9,4,3] [] [] t87168 = true := by
  decide +kernel
def t87167 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t87167_ok : checkTreeNode 12 85 11 [1,0,5,0,6,2,0,0,9,4,3] [10] [] t87167 = true := by
  decide +kernel
def t87166 : CertTree := (.branch false t124262 [(1,t124263),(3,t124264),(6,t124265)])
theorem t87166_ok : checkTreeNode 12 85 11 [1,0,5,0,6,2,0,9,10,4,3] [] [] t87166 = true := by
  dsimp only [t87166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124262_ok,t124263_ok,t124264_ok,t124265_ok]
  decide +kernel
def t87165 : CertTree := (.dual 10005 [(667,p 0x5cb4a05a4e2d261692911c831a3082),(1666,p 0xa1082)] [])
theorem t87165_ok : checkTreeNode 12 85 11 [1,0,5,0,6,2,10,9,0,4,3] [] [] t87165 = true := by
  decide +kernel
def t87164 : CertTree := (.dual 10000 [(60,p 0x5cb4a0990730739439c81ce3162882),(181,p 0x5cb4a0990730739439c81ce3122082),(964,p 0x172d282641cc1ce5122082),(60,p 0x1729282641cc1ce5122082),(181,p 0x1725282241cc1ce5122082),(120,p 0x1694911ce6122082),(121,p 0x1294911ce60e1882)] [])
theorem t87164_ok : checkTreeNode 12 85 11 [1,0,5,10,6,2,0,9,0,4,3] [] [] t87164 = true := by
  decide +kernel
def t87163 : CertTree := (.advance 0 2 t124261)
theorem t87163_ok : checkTreeNode 12 85 11 [1,10,5,0,6,2,0,9,0,4,3] [] [] t87163 = true := by
  dsimp only [t87163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124261_ok]
  decide +kernel
def t87162 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t87162_ok : checkTreeNode 12 85 11 [1,0,5,0,6,2,0,9,0,4,3] [10] [] t87162 = true := by
  decide +kernel
def t87161 : CertTree := (.conflictDup 4 7 8 11)
theorem t87161_ok : checkTreeNode 12 85 11 [1,0,5,0,6,2,9,0,10,4,3] [] [] t87161 = true := by
  decide +kernel
def t87160 : CertTree := (.dual 10005 [(667,p 0x5cb4a05a4e2d261692911c831a3082),(1666,p 0xa1082)] [])
theorem t87160_ok : checkTreeNode 12 85 11 [1,0,5,0,6,2,9,10,0,4,3] [] [] t87160 = true := by
  decide +kernel
def t87159 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t87159_ok : checkTreeNode 12 85 11 [1,0,5,10,6,2,9,0,0,4,3] [] [] t87159 = true := by
  decide +kernel
def t87158 : CertTree := (.conflictDup 0 2 5 7)
theorem t87158_ok : checkTreeNode 12 85 11 [1,10,5,0,6,2,9,0,0,4,3] [] [] t87158 = true := by
  decide +kernel
def t87157 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t87157_ok : checkTreeNode 12 85 11 [1,0,5,0,6,2,9,0,0,4,3] [10] [] t87157 = true := by
  decide +kernel
def t87156 : CertTree := (.branch false t124256 [(3,t124257),(6,t124258),(7,t124259),(8,t124260)])
theorem t87156_ok : checkTreeNode 12 85 11 [1,9,5,0,6,2,0,0,0,4,3] [] [] t87156 = true := by
  dsimp only [t87156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124256_ok,t124257_ok,t124258_ok,t124259_ok,t124260_ok]
  decide +kernel
def t87155 : CertTree := (.advance 2 4 t124255)
theorem t87155_ok : checkTreeNode 12 85 11 [1,0,5,6,0,2,8,0,9,4,3] [] [] t87155 = true := by
  dsimp only [t87155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124255_ok]
  decide +kernel
def t87154 : CertTree := (.advance 2 4 t124254)
theorem t87154_ok : checkTreeNode 12 85 11 [1,0,5,6,0,2,8,9,0,4,3] [] [] t87154 = true := by
  dsimp only [t87154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124254_ok]
  decide +kernel
def t51245 : CertTree := (.conflictDup 5 8 8 11)
theorem t51245_ok : checkTreeNode 12 85 10 [1,0,5,0,0,2,8,6,9,4,3] [] [] t51245 = true := by
  decide +kernel
def t51244 : CertTree := (.dual 10002 [(244,p 0x2e5a502d271693111c831a3082),(366,p 0x2e5a502d2716930f1c83122082),(1341,p 0x14948910830e1882)] [])
theorem t51244_ok : checkTreeNode 12 85 10 [1,0,5,0,9,2,8,6,0,4,3] [] [] t51244 = true := by
  decide +kernel
def t51243 : CertTree := (.conflictDup 2 4 6 8)
theorem t51243_ok : checkTreeNode 12 85 10 [1,0,5,9,0,2,8,6,0,4,3] [] [] t51243 = true := by
  decide +kernel
def t51242 : CertTree := (.conflictDup 1 3 6 8)
theorem t51242_ok : checkTreeNode 12 85 10 [1,9,5,0,0,2,8,6,0,4,3] [] [] t51242 = true := by
  decide +kernel
def t51241 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t51241_ok : checkTreeNode 12 85 10 [1,0,5,0,0,2,8,6,0,4,3] [9] [] t51241 = true := by
  decide +kernel
def t51240 : CertTree := (.dual 10001 [(1667,p 0x1120e60e728d10830e1882),(833,p 0x78e730d10830e1882)] [])
theorem t51240_ok : checkTreeNode 12 85 10 [1,0,5,0,8,2,0,6,9,4,3] [] [] t51240 = true := by
  decide +kernel
def t51239 : CertTree := (.dual 10006 [(541,p 0x5cb4a05a4e2d2616929120831a3082),(270,p 0x172d2812938d14830e1882),(1757,p 0xa1082)] [])
theorem t51239_ok : checkTreeNode 12 85 10 [1,0,5,0,8,2,9,6,0,4,3] [] [] t51239 = true := by
  decide +kernel
def t51238 : CertTree := (.dual 10000 [(227,p 0x2e5a505cb39851ca20e41a3082),(682,p 0x172d282241cc20e5122082),(455,p 0x172d282241cc1ce50e1882)] [])
theorem t51238_ok : checkTreeNode 12 85 10 [1,0,5,9,8,2,0,6,0,4,3] [] [] t51238 = true := by
  decide +kernel
def t51237 : CertTree := (.conflictDup 0 2 4 6)
theorem t51237_ok : checkTreeNode 12 85 10 [1,9,5,0,8,2,0,6,0,4,3] [] [] t51237 = true := by
  decide +kernel
def t51236 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t51236_ok : checkTreeNode 12 85 10 [1,0,5,0,8,2,0,6,0,4,3] [9] [] t51236 = true := by
  decide +kernel
def t51235 : CertTree := (.conflictDup 2 4 8 10)
theorem t51235_ok : checkTreeNode 12 85 10 [1,0,5,8,0,2,0,6,9,4,3] [] [] t51235 = true := by
  decide +kernel
def t51234 : CertTree := (.branch false t87188 [(1,t87189),(4,t87190),(8,t87191)])
theorem t51234_ok : checkTreeNode 12 85 10 [1,0,5,8,0,2,9,6,0,4,3] [] [] t51234 = true := by
  dsimp only [t51234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87188_ok,t87189_ok,t87190_ok,t87191_ok]
  decide +kernel
def t51233 : CertTree := (.dual 10000 [(227,p 0x2e5a505cb39851ca20e41a3082),(682,p 0x172d282241cc20e5122082),(455,p 0x172d282241cc1ce50e1882)] [])
theorem t51233_ok : checkTreeNode 12 85 10 [1,0,5,8,9,2,0,6,0,4,3] [] [] t51233 = true := by
  decide +kernel
def t51232 : CertTree := (.advance 0 2 t87187)
theorem t51232_ok : checkTreeNode 12 85 10 [1,9,5,8,0,2,0,6,0,4,3] [] [] t51232 = true := by
  dsimp only [t51232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87187_ok]
  decide +kernel
def t51231 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t51231_ok : checkTreeNode 12 85 10 [1,0,5,8,0,2,0,6,0,4,3] [9] [] t51231 = true := by
  decide +kernel
def t51230 : CertTree := (.branch false t87182 [(3,t87183),(4,t87184),(6,t87185),(8,t87186)])
theorem t51230_ok : checkTreeNode 12 85 10 [1,8,5,0,0,2,0,6,0,4,3] [] [] t51230 = true := by
  dsimp only [t51230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87182_ok,t87183_ok,t87184_ok,t87185_ok,t87186_ok]
  decide +kernel
def t51229 : CertTree := (.branch false t87177 [(1,t87178),(3,t87179),(4,t87180),(7,t87181)])
theorem t51229_ok : checkTreeNode 12 85 10 [1,0,5,0,0,2,6,0,9,4,3] [] [] t51229 = true := by
  dsimp only [t51229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87177_ok,t87178_ok,t87179_ok,t87180_ok,t87181_ok]
  decide +kernel
def t51228 : CertTree := (.dual 10002 [(244,p 0xb96940b49c5a4c4511c831a3082),(366,p 0xb96940b49c5a4c44f1c83122082),(1341,p 0x525234910830e1882)] [])
theorem t51228_ok : checkTreeNode 12 85 10 [1,0,5,0,0,2,6,9,0,4,3] [] [] t51228 = true := by
  decide +kernel
def t51227 : CertTree := (.dual 10002 [(217,p 0xbae5a0e2d061482911c831e3882),(218,p 0xbae5a0e2d061482911c831a3082),(435,p 0x5d1210710830b10830e1882),(434,p 0x5d1210710830910830e1882),(435,p 0xb90840910830e1882)] [])
theorem t51227_ok : checkTreeNode 12 85 10 [1,0,5,0,9,2,6,0,0,4,3] [] [] t51227 = true := by
  decide +kernel
def t51226 : CertTree := (.branch false t87172 [(1,t87173),(4,t87174),(7,t87175),(8,t87176)])
theorem t51226_ok : checkTreeNode 12 85 10 [1,0,5,9,0,2,6,0,0,4,3] [] [] t51226 = true := by
  dsimp only [t51226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87172_ok,t87173_ok,t87174_ok,t87175_ok,t87176_ok]
  decide +kernel
def t51225 : CertTree := (.dual 10000 [(3333,p 0x2e89083884187922106),(3334,p 0x2108)] [])
theorem t51225_ok : checkTreeNode 12 85 10 [1,9,5,0,0,2,6,0,0,4,3] [] [] t51225 = true := by
  decide +kernel
def t51224 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t51224_ok : checkTreeNode 12 85 10 [1,0,5,0,0,2,6,0,0,4,3] [9] [] t51224 = true := by
  decide +kernel
def t51223 : CertTree := (.branch false t87167 [(1,t87168),(3,t87169),(6,t87170),(7,t87171)])
theorem t51223_ok : checkTreeNode 12 85 10 [1,0,5,0,6,2,0,0,9,4,3] [] [] t51223 = true := by
  dsimp only [t51223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87167_ok,t87168_ok,t87169_ok,t87170_ok,t87171_ok]
  decide +kernel
def t51222 : CertTree := (.branch false t87162 [(1,t87163),(3,t87164),(6,t87165),(8,t87166)])
theorem t51222_ok : checkTreeNode 12 85 10 [1,0,5,0,6,2,0,9,0,4,3] [] [] t51222 = true := by
  dsimp only [t51222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87162_ok,t87163_ok,t87164_ok,t87165_ok,t87166_ok]
  decide +kernel
def t51221 : CertTree := (.branch false t87157 [(1,t87158),(3,t87159),(7,t87160),(8,t87161)])
theorem t51221_ok : checkTreeNode 12 85 10 [1,0,5,0,6,2,9,0,0,4,3] [] [] t51221 = true := by
  dsimp only [t51221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87157_ok,t87158_ok,t87159_ok,t87160_ok,t87161_ok]
  decide +kernel
def t51220 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t51220_ok : checkTreeNode 12 85 10 [1,0,5,9,6,2,0,0,0,4,3] [] [] t51220 = true := by
  decide +kernel
def t51219 : CertTree := (.advance 0 2 t87156)
theorem t51219_ok : checkTreeNode 12 85 10 [1,9,5,0,6,2,0,0,0,4,3] [] [] t51219 = true := by
  dsimp only [t51219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87156_ok]
  decide +kernel
def t51218 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t51218_ok : checkTreeNode 12 85 10 [1,0,5,0,6,2,0,0,0,4,3] [9] [] t51218 = true := by
  decide +kernel
def t51217 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t51217_ok : checkTreeNode 12 85 10 [1,0,5,6,0,2,0,9,8,4,3] [] [] t51217 = true := by
  decide +kernel
def t51216 : CertTree := (.conflictDup 2 4 5 7)
theorem t51216_ok : checkTreeNode 12 85 10 [1,0,5,6,0,2,9,0,8,4,3] [] [] t51216 = true := by
  decide +kernel
def t51215 : CertTree := (.conflictDup 3 5 8 11)
theorem t51215_ok : checkTreeNode 12 85 10 [1,0,5,6,9,2,0,0,8,4,3] [] [] t51215 = true := by
  decide +kernel
def t51214 : CertTree := (.conflictDup 0 3 8 11)
theorem t51214_ok : checkTreeNode 12 85 10 [1,9,5,6,0,2,0,0,8,4,3] [] [] t51214 = true := by
  decide +kernel
def t51213 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t51213_ok : checkTreeNode 12 85 10 [1,0,5,6,0,2,0,0,8,4,3] [9] [] t51213 = true := by
  decide +kernel
def t51212 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t51212_ok : checkTreeNode 12 85 10 [1,0,5,6,0,2,0,8,9,4,3] [] [] t51212 = true := by
  decide +kernel
def t51211 : CertTree := (.conflictDup 2 4 5 7)
theorem t51211_ok : checkTreeNode 12 85 10 [1,0,5,6,0,2,9,8,0,4,3] [] [] t51211 = true := by
  decide +kernel
def t51210 : CertTree := (.conflictDup 2 4 4 6)
theorem t51210_ok : checkTreeNode 12 85 10 [1,0,5,6,9,2,0,8,0,4,3] [] [] t51210 = true := by
  decide +kernel
def t51209 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t51209_ok : checkTreeNode 12 85 10 [1,9,5,6,0,2,0,8,0,4,3] [] [] t51209 = true := by
  decide +kernel
def t51208 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t51208_ok : checkTreeNode 12 85 10 [1,0,5,6,0,2,0,8,0,4,3] [9] [] t51208 = true := by
  decide +kernel
def t51207 : CertTree := (.advance 5 7 t87155)
theorem t51207_ok : checkTreeNode 12 85 10 [1,0,5,6,0,2,8,0,9,4,3] [] [] t51207 = true := by
  dsimp only [t51207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87155_ok]
  decide +kernel
def t51206 : CertTree := (.advance 5 7 t87154)
theorem t51206_ok : checkTreeNode 12 85 10 [1,0,5,6,0,2,8,9,0,4,3] [] [] t51206 = true := by
  dsimp only [t51206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87154_ok]
  decide +kernel
def t51205 : CertTree := (.conflictDup 2 4 4 6)
theorem t51205_ok : checkTreeNode 12 85 10 [1,0,5,6,9,2,8,0,0,4,3] [] [] t51205 = true := by
  decide +kernel
def t51204 : CertTree := (.conflictDup 0 2 5 7)
theorem t51204_ok : checkTreeNode 12 85 10 [1,9,5,6,0,2,8,0,0,4,3] [] [] t51204 = true := by
  decide +kernel
def t51203 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t51203_ok : checkTreeNode 12 85 10 [1,0,5,6,0,2,8,0,0,4,3] [9] [] t51203 = true := by
  decide +kernel
def t26831 : CertTree := (.dual 10000 [(122,p 0x2e51cc44d1883122082),(488,p 0x2241cc3cd1883122082),(488,p 0x2241cc3cd10830e1882),(487,p 0x2241cc34d10830e1882),(610,p 0x2239cc34910830e1882)] [])
theorem t26831_ok : checkTreeNode 12 85 9 [1,0,5,0,0,2,0,8,6,4,3] [] [] t26831 = true := by
  decide +kernel
def t26830 : CertTree := (.conflictDup 5 7 8 10)
theorem t26830_ok : checkTreeNode 12 85 9 [1,0,5,0,0,2,8,0,6,4,3] [] [] t26830 = true := by
  decide +kernel
def t26829 : CertTree := (.conflictDup 4 6 8 10)
theorem t26829_ok : checkTreeNode 12 85 9 [1,0,5,0,8,2,0,0,6,4,3] [] [] t26829 = true := by
  decide +kernel
def t26828 : CertTree := (.conflictDup 2 4 8 11)
theorem t26828_ok : checkTreeNode 12 85 9 [1,0,5,8,0,2,0,0,6,4,3] [] [] t26828 = true := by
  decide +kernel
def t26827 : CertTree := (.conflictDup 1 3 8 11)
theorem t26827_ok : checkTreeNode 12 85 9 [1,8,5,0,0,2,0,0,6,4,3] [] [] t26827 = true := by
  decide +kernel
def t26826 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t26826_ok : checkTreeNode 12 85 9 [1,0,5,0,0,2,0,0,6,4,3] [8] [] t26826 = true := by
  decide +kernel
def t26825 : CertTree := (.dual 10000 [(122,p 0x2e51cc44d1883122082),(488,p 0x2241cc3cd1883122082),(488,p 0x2241cc3cd10830e1882),(487,p 0x2241cc34d10830e1882),(610,p 0x2239cc34910830e1882)] [])
theorem t26825_ok : checkTreeNode 12 85 9 [1,0,5,0,0,2,0,6,8,4,3] [] [] t26825 = true := by
  decide +kernel
def t26824 : CertTree := (.branch false t51241 [(1,t51242),(3,t51243),(4,t51244),(8,t51245)])
theorem t26824_ok : checkTreeNode 12 85 9 [1,0,5,0,0,2,8,6,0,4,3] [] [] t26824 = true := by
  dsimp only [t26824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51241_ok,t51242_ok,t51243_ok,t51244_ok,t51245_ok]
  decide +kernel
def t26823 : CertTree := (.branch false t51236 [(1,t51237),(3,t51238),(6,t51239),(8,t51240)])
theorem t26823_ok : checkTreeNode 12 85 9 [1,0,5,0,8,2,0,6,0,4,3] [] [] t26823 = true := by
  dsimp only [t26823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51236_ok,t51237_ok,t51238_ok,t51239_ok,t51240_ok]
  decide +kernel
def t26822 : CertTree := (.branch false t51231 [(1,t51232),(4,t51233),(6,t51234),(8,t51235)])
theorem t26822_ok : checkTreeNode 12 85 9 [1,0,5,8,0,2,0,6,0,4,3] [] [] t26822 = true := by
  dsimp only [t26822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51231_ok,t51232_ok,t51233_ok,t51234_ok,t51235_ok]
  decide +kernel
def t26821 : CertTree := (.advance 0 2 t51230)
theorem t26821_ok : checkTreeNode 12 85 9 [1,8,5,0,0,2,0,6,0,4,3] [] [] t26821 = true := by
  dsimp only [t26821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51230_ok]
  decide +kernel
def t26820 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t26820_ok : checkTreeNode 12 85 9 [1,0,5,0,0,2,0,6,0,4,3] [8] [] t26820 = true := by
  decide +kernel
def t26819 : CertTree := (.branch false t51224 [(1,t51225),(3,t51226),(4,t51227),(7,t51228),(8,t51229)])
theorem t26819_ok : checkTreeNode 12 85 9 [1,0,5,0,0,2,6,0,0,4,3] [] [] t26819 = true := by
  dsimp only [t26819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51224_ok,t51225_ok,t51226_ok,t51227_ok,t51228_ok,t51229_ok]
  decide +kernel
def t26818 : CertTree := (.branch false t51218 [(1,t51219),(3,t51220),(6,t51221),(7,t51222),(8,t51223)])
theorem t26818_ok : checkTreeNode 12 85 9 [1,0,5,0,6,2,0,0,0,4,3] [] [] t26818 = true := by
  dsimp only [t26818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51218_ok,t51219_ok,t51220_ok,t51221_ok,t51222_ok,t51223_ok]
  decide +kernel
def t26817 : CertTree := (.branch false t51213 [(1,t51214),(4,t51215),(6,t51216),(7,t51217)])
theorem t26817_ok : checkTreeNode 12 85 9 [1,0,5,6,0,2,0,0,8,4,3] [] [] t26817 = true := by
  dsimp only [t26817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51213_ok,t51214_ok,t51215_ok,t51216_ok,t51217_ok]
  decide +kernel
def t26816 : CertTree := (.branch false t51208 [(1,t51209),(4,t51210),(6,t51211),(8,t51212)])
theorem t26816_ok : checkTreeNode 12 85 9 [1,0,5,6,0,2,0,8,0,4,3] [] [] t26816 = true := by
  dsimp only [t26816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51208_ok,t51209_ok,t51210_ok,t51211_ok,t51212_ok]
  decide +kernel
def t26815 : CertTree := (.branch false t51203 [(1,t51204),(4,t51205),(7,t51206),(8,t51207)])
theorem t26815_ok : checkTreeNode 12 85 9 [1,0,5,6,0,2,8,0,0,4,3] [] [] t26815 = true := by
  dsimp only [t26815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51203_ok,t51204_ok,t51205_ok,t51206_ok,t51207_ok]
  decide +kernel
def t26814 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t26814_ok : checkTreeNode 12 85 9 [1,0,5,6,8,2,0,0,0,4,3] [] [] t26814 = true := by
  decide +kernel
def t26813 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t26813_ok : checkTreeNode 12 85 9 [1,8,5,6,0,2,0,0,0,4,3] [] [] t26813 = true := by
  decide +kernel
def t26812 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t26812_ok : checkTreeNode 12 85 9 [1,0,5,6,0,2,0,0,0,4,3] [8] [] t26812 = true := by
  decide +kernel
def t13361 : CertTree := (.branch false t26826 [(1,t26827),(3,t26828),(4,t26829),(6,t26830),(7,t26831)])
theorem t13361_ok : checkTreeNode 12 85 8 [1,0,5,0,0,2,0,0,6,4,3] [] [] t13361 = true := by
  dsimp only [t13361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26826_ok,t26827_ok,t26828_ok,t26829_ok,t26830_ok,t26831_ok]
  decide +kernel
def t13360 : CertTree := (.branch false t26820 [(1,t26821),(3,t26822),(4,t26823),(6,t26824),(8,t26825)])
theorem t13360_ok : checkTreeNode 12 85 8 [1,0,5,0,0,2,0,6,0,4,3] [] [] t13360 = true := by
  dsimp only [t13360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26820_ok,t26821_ok,t26822_ok,t26823_ok,t26824_ok,t26825_ok]
  decide +kernel
def t13359 : CertTree := (.advance 5 7 t26819)
theorem t13359_ok : checkTreeNode 12 85 8 [1,0,5,0,0,2,6,0,0,4,3] [] [] t13359 = true := by
  dsimp only [t13359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26819_ok]
  decide +kernel
def t13358 : CertTree := (.advance 4 6 t26818)
theorem t13358_ok : checkTreeNode 12 85 8 [1,0,5,0,6,2,0,0,0,4,3] [] [] t13358 = true := by
  dsimp only [t13358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26818_ok]
  decide +kernel
def t13357 : CertTree := (.branch false t26812 [(1,t26813),(4,t26814),(6,t26815),(7,t26816),(8,t26817)])
theorem t13357_ok : checkTreeNode 12 85 8 [1,0,5,6,0,2,0,0,0,4,3] [] [] t13357 = true := by
  dsimp only [t13357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26812_ok,t26813_ok,t26814_ok,t26815_ok,t26816_ok,t26817_ok]
  decide +kernel
def t5925 : CertTree := (.advance 9 11 t13361)
theorem t5925_ok : checkTreeNode 12 85 7 [1,0,5,0,0,2,0,0,6,4,3] [] [] t5925 = true := by
  dsimp only [t5925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13361_ok]
  decide +kernel
def t5924 : CertTree := (.advance 9 11 t13360)
theorem t5924_ok : checkTreeNode 12 85 7 [1,0,5,0,0,2,0,6,0,4,3] [] [] t5924 = true := by
  dsimp only [t5924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13360_ok]
  decide +kernel
def t5923 : CertTree := (.advance 9 11 t13359)
theorem t5923_ok : checkTreeNode 12 85 7 [1,0,5,0,0,2,6,0,0,4,3] [] [] t5923 = true := by
  dsimp only [t5923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13359_ok]
  decide +kernel
def t5922 : CertTree := (.advance 9 11 t13358)
theorem t5922_ok : checkTreeNode 12 85 7 [1,0,5,0,6,2,0,0,0,4,3] [] [] t5922 = true := by
  dsimp only [t5922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13358_ok]
  decide +kernel
def t5921 : CertTree := (.advance 9 11 t13357)
theorem t5921_ok : checkTreeNode 12 85 7 [1,0,5,6,0,2,0,0,0,4,3] [] [] t5921 = true := by
  dsimp only [t5921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13357_ok]
  decide +kernel
def t5920 : CertTree := (.conflictDup 0 2 9 11)
theorem t5920_ok : checkTreeNode 12 85 7 [1,6,5,0,0,2,0,0,0,4,3] [] [] t5920 = true := by
  decide +kernel
def t5919 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t5919_ok : checkTreeNode 12 85 7 [1,0,5,0,0,2,0,0,0,4,3] [6] [] t5919 = true := by
  decide +kernel
def t2179 : CertTree := (.branch false t5919 [(1,t5920),(3,t5921),(4,t5922),(6,t5923),(7,t5924),(8,t5925)])
theorem t2179_ok : checkTreeNode 12 85 6 [1,0,5,0,0,2,0,0,0,4,3] [] [] t2179 = true := by
  dsimp only [t2179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5919_ok,t5920_ok,t5921_ok,t5922_ok,t5923_ok,t5924_ok,t5925_ok]
  decide +kernel
end Pure12L85
