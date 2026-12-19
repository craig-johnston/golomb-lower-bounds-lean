import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210795 : CertTree := (.conflictDup 5 8 8 11)
theorem t210795_ok : checkTreeNode 12 85 17 [1,8,14,12,7,6,4,11,16,3,2] [] [] t210795 = true := by
  decide +kernel
def t210794 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210794_ok : checkTreeNode 12 85 17 [1,8,14,12,7,6,4,11,0,3,2] [16] [] t210794 = true := by
  decide +kernel
def t209909 : CertTree := (.branch false t210794 [(8,t210795)])
theorem t209909_ok : checkTreeNode 12 85 16 [1,8,14,12,7,6,4,11,0,3,2] [] [] t209909 = true := by
  dsimp only [t209909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210794_ok,t210795_ok]
  decide +kernel
def t209908 : CertTree := (.conflictDup 0 3 8 11)
theorem t209908_ok : checkTreeNode 12 85 16 [1,8,11,14,7,6,4,12,15,3,2] [] [] t209908 = true := by
  decide +kernel
def t209907 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209907_ok : checkTreeNode 12 85 16 [1,8,11,14,7,6,4,12,0,3,2] [15] [] t209907 = true := by
  decide +kernel
def t206953 : CertTree := (.conflictDup 0 3 8 11)
theorem t206953_ok : checkTreeNode 12 85 15 [1,7,11,9,12,13,4,6,14,3,2] [] [] t206953 = true := by
  decide +kernel
def t206952 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t206952_ok : checkTreeNode 12 85 15 [1,7,11,9,12,13,4,6,0,3,2] [14] [] t206952 = true := by
  decide +kernel
def t206951 : CertTree := (.conflictDup 0 3 8 10)
theorem t206951_ok : checkTreeNode 12 85 15 [1,7,9,13,12,11,4,6,14,3,2] [] [] t206951 = true := by
  decide +kernel
def t206950 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t206950_ok : checkTreeNode 12 85 15 [1,7,9,13,12,11,4,6,0,3,2] [14] [] t206950 = true := by
  decide +kernel
def t206949 : CertTree := (.conflictDup 3 5 8 11)
theorem t206949_ok : checkTreeNode 12 85 15 [1,8,0,12,7,6,4,11,14,3,2] [] [] t206949 = true := by
  decide +kernel
def t206948 : CertTree := (.advance 6 8 t209909)
theorem t206948_ok : checkTreeNode 12 85 15 [1,8,14,12,7,6,4,11,0,3,2] [] [] t206948 = true := by
  dsimp only [t206948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209909_ok]
  decide +kernel
def t206947 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206947_ok : checkTreeNode 12 85 15 [1,8,0,12,7,6,4,11,0,3,2] [14] [] t206947 = true := by
  decide +kernel
def t206946 : CertTree := (.conflictDup 4 7 8 10)
theorem t206946_ok : checkTreeNode 12 85 15 [1,8,0,11,7,6,4,12,14,3,2] [] [] t206946 = true := by
  decide +kernel
def t206945 : CertTree := (.conflictDup 1 3 5 8)
theorem t206945_ok : checkTreeNode 12 85 15 [1,8,14,11,7,6,4,12,0,3,2] [] [] t206945 = true := by
  decide +kernel
def t206944 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206944_ok : checkTreeNode 12 85 15 [1,8,0,11,7,6,4,12,0,3,2] [14] [] t206944 = true := by
  decide +kernel
def t206943 : CertTree := (.conflictDup 4 7 8 10)
theorem t206943_ok : checkTreeNode 12 85 15 [1,8,12,11,7,6,4,0,14,3,2] [] [] t206943 = true := by
  decide +kernel
def t206942 : CertTree := (.conflictDup 3 5 6 8)
theorem t206942_ok : checkTreeNode 12 85 15 [1,8,12,11,7,6,4,14,0,3,2] [] [] t206942 = true := by
  decide +kernel
def t206941 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t206941_ok : checkTreeNode 12 85 15 [1,8,12,11,7,6,4,0,0,3,2] [14] [] t206941 = true := by
  decide +kernel
def t206940 : CertTree := (.conflictDup 1 3 8 11)
theorem t206940_ok : checkTreeNode 12 85 15 [1,8,11,0,7,6,4,12,14,3,2] [] [] t206940 = true := by
  decide +kernel
def t206939 : CertTree := (.branch false t209907 [(8,t209908)])
theorem t206939_ok : checkTreeNode 12 85 15 [1,8,11,14,7,6,4,12,0,3,2] [] [] t206939 = true := by
  dsimp only [t206939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209907_ok,t209908_ok]
  decide +kernel
def t206938 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206938_ok : checkTreeNode 12 85 15 [1,8,11,0,7,6,4,12,0,3,2] [14] [] t206938 = true := by
  decide +kernel
def t198265 : CertTree := (.conflictDup 1 3 8 11)
theorem t198265_ok : checkTreeNode 12 85 14 [1,11,7,9,8,0,4,6,13,3,2] [] [] t198265 = true := by
  decide +kernel
def t198264 : CertTree := (.conflictDup 3 5 5 7)
theorem t198264_ok : checkTreeNode 12 85 14 [1,11,7,9,8,13,4,6,0,3,2] [] [] t198264 = true := by
  decide +kernel
def t198263 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198263_ok : checkTreeNode 12 85 14 [1,11,7,9,8,0,4,6,0,3,2] [13] [] t198263 = true := by
  decide +kernel
def t198262 : CertTree := (.conflictDup 1 3 8 11)
theorem t198262_ok : checkTreeNode 12 85 14 [1,11,7,8,9,0,4,6,13,3,2] [] [] t198262 = true := by
  decide +kernel
def t198261 : CertTree := (.conflictDup 3 5 5 7)
theorem t198261_ok : checkTreeNode 12 85 14 [1,11,7,8,9,13,4,6,0,3,2] [] [] t198261 = true := by
  decide +kernel
def t198260 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198260_ok : checkTreeNode 12 85 14 [1,11,7,8,9,0,4,6,0,3,2] [13] [] t198260 = true := by
  decide +kernel
def t198259 : CertTree := (.conflictDup 0 3 8 10)
theorem t198259_ok : checkTreeNode 12 85 14 [1,8,7,12,11,0,4,6,13,3,2] [] [] t198259 = true := by
  decide +kernel
def t198258 : CertTree := (.conflictDup 3 5 5 8)
theorem t198258_ok : checkTreeNode 12 85 14 [1,8,7,12,11,13,4,6,0,3,2] [] [] t198258 = true := by
  decide +kernel
def t198257 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198257_ok : checkTreeNode 12 85 14 [1,8,7,12,11,0,4,6,0,3,2] [13] [] t198257 = true := by
  decide +kernel
def t198256 : CertTree := (.conflictDup 2 4 8 11)
theorem t198256_ok : checkTreeNode 12 85 14 [1,8,7,11,12,0,4,6,13,3,2] [] [] t198256 = true := by
  decide +kernel
def t198255 : CertTree := (.conflictDup 3 5 5 8)
theorem t198255_ok : checkTreeNode 12 85 14 [1,8,7,11,12,13,4,6,0,3,2] [] [] t198255 = true := by
  decide +kernel
def t198254 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198254_ok : checkTreeNode 12 85 14 [1,8,7,11,12,0,4,6,0,3,2] [13] [] t198254 = true := by
  decide +kernel
def t198253 : CertTree := (.conflictDup 5 7 8 10)
theorem t198253_ok : checkTreeNode 12 85 14 [1,7,0,11,9,12,4,6,13,3,2] [] [] t198253 = true := by
  decide +kernel
def t198252 : CertTree := (.conflictDup 1 4 4 8)
theorem t198252_ok : checkTreeNode 12 85 14 [1,7,13,11,9,12,4,6,0,3,2] [] [] t198252 = true := by
  decide +kernel
def t198251 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198251_ok : checkTreeNode 12 85 14 [1,7,0,11,9,12,4,6,0,3,2] [13] [] t198251 = true := by
  decide +kernel
def t198250 : CertTree := (.conflictDup 1 3 8 11)
theorem t198250_ok : checkTreeNode 12 85 14 [1,7,11,0,9,12,4,6,13,3,2] [] [] t198250 = true := by
  decide +kernel
def t198249 : CertTree := (.conflictDup 3 5 5 8)
theorem t198249_ok : checkTreeNode 12 85 14 [1,7,11,13,9,12,4,6,0,3,2] [] [] t198249 = true := by
  decide +kernel
def t198248 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t198248_ok : checkTreeNode 12 85 14 [1,7,11,0,9,12,4,6,0,3,2] [13] [] t198248 = true := by
  decide +kernel
def t198247 : CertTree := (.conflictDup 1 3 8 11)
theorem t198247_ok : checkTreeNode 12 85 14 [1,7,11,12,9,0,4,6,13,3,2] [] [] t198247 = true := by
  decide +kernel
def t198246 : CertTree := (.conflictDup 2 4 5 8)
theorem t198246_ok : checkTreeNode 12 85 14 [1,7,11,12,9,13,4,6,0,3,2] [] [] t198246 = true := by
  decide +kernel
def t198245 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198245_ok : checkTreeNode 12 85 14 [1,7,11,12,9,0,4,6,0,3,2] [13] [] t198245 = true := by
  decide +kernel
def t198244 : CertTree := (.conflictDup 5 7 8 10)
theorem t198244_ok : checkTreeNode 12 85 14 [1,7,0,9,11,12,4,6,13,3,2] [] [] t198244 = true := by
  decide +kernel
def t198243 : CertTree := (.conflictDup 2 4 5 8)
theorem t198243_ok : checkTreeNode 12 85 14 [1,7,13,9,11,12,4,6,0,3,2] [] [] t198243 = true := by
  decide +kernel
def t198242 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198242_ok : checkTreeNode 12 85 14 [1,7,0,9,11,12,4,6,0,3,2] [13] [] t198242 = true := by
  decide +kernel
def t198241 : CertTree := (.conflictDup 1 3 8 11)
theorem t198241_ok : checkTreeNode 12 85 14 [1,7,11,9,0,12,4,6,13,3,2] [] [] t198241 = true := by
  decide +kernel
def t198240 : CertTree := (.conflictDup 3 5 5 8)
theorem t198240_ok : checkTreeNode 12 85 14 [1,7,11,9,13,12,4,6,0,3,2] [] [] t198240 = true := by
  decide +kernel
def t198239 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t198239_ok : checkTreeNode 12 85 14 [1,7,11,9,0,12,4,6,0,3,2] [13] [] t198239 = true := by
  decide +kernel
def t198238 : CertTree := (.conflictDup 1 3 8 11)
theorem t198238_ok : checkTreeNode 12 85 14 [1,7,11,9,12,0,4,6,13,3,2] [] [] t198238 = true := by
  decide +kernel
def t198237 : CertTree := (.branch false t206952 [(8,t206953)])
theorem t198237_ok : checkTreeNode 12 85 14 [1,7,11,9,12,13,4,6,0,3,2] [] [] t198237 = true := by
  dsimp only [t198237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206952_ok,t206953_ok]
  decide +kernel
def t198236 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198236_ok : checkTreeNode 12 85 14 [1,7,11,9,12,0,4,6,0,3,2] [13] [] t198236 = true := by
  decide +kernel
def t198235 : CertTree := (.conflictDup 1 3 8 10)
theorem t198235_ok : checkTreeNode 12 85 14 [1,7,9,0,12,11,4,6,13,3,2] [] [] t198235 = true := by
  decide +kernel
def t198234 : CertTree := (.branch false t206950 [(8,t206951)])
theorem t198234_ok : checkTreeNode 12 85 14 [1,7,9,13,12,11,4,6,0,3,2] [] [] t198234 = true := by
  dsimp only [t198234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206950_ok,t206951_ok]
  decide +kernel
def t198233 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t198233_ok : checkTreeNode 12 85 14 [1,7,9,0,12,11,4,6,0,3,2] [13] [] t198233 = true := by
  decide +kernel
def t198232 : CertTree := (.conflictDup 1 3 8 10)
theorem t198232_ok : checkTreeNode 12 85 14 [1,7,9,12,11,0,4,6,13,3,2] [] [] t198232 = true := by
  decide +kernel
def t198231 : CertTree := (.conflictDup 3 5 5 8)
theorem t198231_ok : checkTreeNode 12 85 14 [1,7,9,12,11,13,4,6,0,3,2] [] [] t198231 = true := by
  decide +kernel
def t198230 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198230_ok : checkTreeNode 12 85 14 [1,7,9,12,11,0,4,6,0,3,2] [13] [] t198230 = true := by
  decide +kernel
def t198229 : CertTree := (.conflictDup 1 3 8 10)
theorem t198229_ok : checkTreeNode 12 85 14 [1,7,9,11,12,0,4,6,13,3,2] [] [] t198229 = true := by
  decide +kernel
def t198228 : CertTree := (.conflictDup 3 5 5 8)
theorem t198228_ok : checkTreeNode 12 85 14 [1,7,9,11,12,13,4,6,0,3,2] [] [] t198228 = true := by
  decide +kernel
def t198227 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198227_ok : checkTreeNode 12 85 14 [1,7,9,11,12,0,4,6,0,3,2] [13] [] t198227 = true := by
  decide +kernel
def t198226 : CertTree := (.branch false t206947 [(2,t206948),(8,t206949)])
theorem t198226_ok : checkTreeNode 12 85 14 [1,8,0,12,7,6,4,11,0,3,2] [] [] t198226 = true := by
  dsimp only [t198226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206947_ok,t206948_ok,t206949_ok]
  decide +kernel
def t198225 : CertTree := (.branch false t206944 [(2,t206945),(8,t206946)])
theorem t198225_ok : checkTreeNode 12 85 14 [1,8,0,11,7,6,4,12,0,3,2] [] [] t198225 = true := by
  dsimp only [t198225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206944_ok,t206945_ok,t206946_ok]
  decide +kernel
def t198224 : CertTree := (.branch false t206941 [(7,t206942),(8,t206943)])
theorem t198224_ok : checkTreeNode 12 85 14 [1,8,12,11,7,6,4,0,0,3,2] [] [] t198224 = true := by
  dsimp only [t198224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206941_ok,t206942_ok,t206943_ok]
  decide +kernel
def t198223 : CertTree := (.branch false t206938 [(3,t206939),(8,t206940)])
theorem t198223_ok : checkTreeNode 12 85 14 [1,8,11,0,7,6,4,12,0,3,2] [] [] t198223 = true := by
  dsimp only [t198223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206938_ok,t206939_ok,t206940_ok]
  decide +kernel
def t179000 : CertTree := (.branch false t198263 [(5,t198264),(8,t198265)])
theorem t179000_ok : checkTreeNode 12 85 13 [1,11,7,9,8,0,4,6,0,3,2] [] [] t179000 = true := by
  dsimp only [t179000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198263_ok,t198264_ok,t198265_ok]
  decide +kernel
def t178999 : CertTree := (.branch false t198260 [(5,t198261),(8,t198262)])
theorem t178999_ok : checkTreeNode 12 85 13 [1,11,7,8,9,0,4,6,0,3,2] [] [] t178999 = true := by
  dsimp only [t178999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198260_ok,t198261_ok,t198262_ok]
  decide +kernel
def t178998 : CertTree := (.conflictDup 1 3 8 10)
theorem t178998_ok : checkTreeNode 12 85 13 [1,8,7,0,11,0,4,6,12,3,2] [] [] t178998 = true := by
  decide +kernel
def t178997 : CertTree := (.conflictDup 0 3 5 7)
theorem t178997_ok : checkTreeNode 12 85 13 [1,8,7,0,11,12,4,6,0,3,2] [] [] t178997 = true := by
  decide +kernel
def t178996 : CertTree := (.branch false t198257 [(5,t198258),(8,t198259)])
theorem t178996_ok : checkTreeNode 12 85 13 [1,8,7,12,11,0,4,6,0,3,2] [] [] t178996 = true := by
  dsimp only [t178996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198257_ok,t198258_ok,t198259_ok]
  decide +kernel
def t178995 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t178995_ok : checkTreeNode 12 85 13 [1,8,7,0,11,0,4,6,0,3,2] [12] [] t178995 = true := by
  decide +kernel
def t178994 : CertTree := (.conflictDup 1 3 8 10)
theorem t178994_ok : checkTreeNode 12 85 13 [1,8,7,11,0,0,4,6,12,3,2] [] [] t178994 = true := by
  decide +kernel
def t178993 : CertTree := (.conflictDup 0 3 5 7)
theorem t178993_ok : checkTreeNode 12 85 13 [1,8,7,11,0,12,4,6,0,3,2] [] [] t178993 = true := by
  decide +kernel
def t178992 : CertTree := (.branch false t198254 [(5,t198255),(8,t198256)])
theorem t178992_ok : checkTreeNode 12 85 13 [1,8,7,11,12,0,4,6,0,3,2] [] [] t178992 = true := by
  dsimp only [t178992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198254_ok,t198255_ok,t198256_ok]
  decide +kernel
def t178991 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t178991_ok : checkTreeNode 12 85 13 [1,8,7,11,0,0,4,6,0,3,2] [12] [] t178991 = true := by
  decide +kernel
def t178990 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t178990_ok : checkTreeNode 12 85 13 [1,7,0,0,11,9,4,6,12,3,2] [] [] t178990 = true := by
  decide +kernel
def t178989 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c2c418820c2),(4,p 0x18c6)] [])
theorem t178989_ok : checkTreeNode 12 85 13 [1,7,0,12,11,9,4,6,0,3,2] [] [] t178989 = true := by
  decide +kernel
def t178988 : CertTree := (.conflictDup 1 3 5 8)
theorem t178988_ok : checkTreeNode 12 85 13 [1,7,12,0,11,9,4,6,0,3,2] [] [] t178988 = true := by
  decide +kernel
def t178987 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t178987_ok : checkTreeNode 12 85 13 [1,7,0,0,11,9,4,6,0,3,2] [12] [] t178987 = true := by
  decide +kernel
def t178986 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t178986_ok : checkTreeNode 12 85 13 [1,7,0,11,0,9,4,6,12,3,2] [] [] t178986 = true := by
  decide +kernel
def t178985 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c2c418820c2),(4,p 0x18c6)] [])
theorem t178985_ok : checkTreeNode 12 85 13 [1,7,0,11,12,9,4,6,0,3,2] [] [] t178985 = true := by
  decide +kernel
def t178984 : CertTree := (.conflictDup 1 3 5 8)
theorem t178984_ok : checkTreeNode 12 85 13 [1,7,12,11,0,9,4,6,0,3,2] [] [] t178984 = true := by
  decide +kernel
def t178983 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t178983_ok : checkTreeNode 12 85 13 [1,7,0,11,0,9,4,6,0,3,2] [12] [] t178983 = true := by
  decide +kernel
def t178982 : CertTree := (.conflictDup 5 7 8 10)
theorem t178982_ok : checkTreeNode 12 85 13 [1,7,0,0,9,11,4,6,12,3,2] [] [] t178982 = true := by
  decide +kernel
def t178981 : CertTree := (.conflictDup 3 5 5 8)
theorem t178981_ok : checkTreeNode 12 85 13 [1,7,0,12,9,11,4,6,0,3,2] [] [] t178981 = true := by
  decide +kernel
def t178980 : CertTree := (.conflictDup 0 3 4 6)
theorem t178980_ok : checkTreeNode 12 85 13 [1,7,12,0,9,11,4,6,0,3,2] [] [] t178980 = true := by
  decide +kernel
def t178979 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t178979_ok : checkTreeNode 12 85 13 [1,7,0,0,9,11,4,6,0,3,2] [12] [] t178979 = true := by
  decide +kernel
def t178978 : CertTree := (.dual 4 [(1,p 0x1e398a24318818c2)] [])
theorem t178978_ok : checkTreeNode 12 85 13 [1,7,0,11,9,0,4,6,12,3,2] [] [] t178978 = true := by
  decide +kernel
def t178977 : CertTree := (.branch false t198251 [(2,t198252),(8,t198253)])
theorem t178977_ok : checkTreeNode 12 85 13 [1,7,0,11,9,12,4,6,0,3,2] [] [] t178977 = true := by
  dsimp only [t178977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198251_ok,t198252_ok,t198253_ok]
  decide +kernel
def t178976 : CertTree := (.conflictDup 0 3 3 5)
theorem t178976_ok : checkTreeNode 12 85 13 [1,7,12,11,9,0,4,6,0,3,2] [] [] t178976 = true := by
  decide +kernel
def t178975 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t178975_ok : checkTreeNode 12 85 13 [1,7,0,11,9,0,4,6,0,3,2] [12] [] t178975 = true := by
  decide +kernel
def t178974 : CertTree := (.conflictDup 1 3 7 9)
theorem t178974_ok : checkTreeNode 12 85 13 [1,7,11,0,9,0,4,6,12,3,2] [] [] t178974 = true := by
  decide +kernel
def t178973 : CertTree := (.branch false t198248 [(3,t198249),(8,t198250)])
theorem t178973_ok : checkTreeNode 12 85 13 [1,7,11,0,9,12,4,6,0,3,2] [] [] t178973 = true := by
  dsimp only [t178973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198248_ok,t198249_ok,t198250_ok]
  decide +kernel
def t178972 : CertTree := (.branch false t198245 [(5,t198246),(8,t198247)])
theorem t178972_ok : checkTreeNode 12 85 13 [1,7,11,12,9,0,4,6,0,3,2] [] [] t178972 = true := by
  dsimp only [t178972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198245_ok,t198246_ok,t198247_ok]
  decide +kernel
def t178971 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t178971_ok : checkTreeNode 12 85 13 [1,7,11,0,9,0,4,6,0,3,2] [12] [] t178971 = true := by
  decide +kernel
def t178970 : CertTree := (.conflictDup 5 7 8 10)
theorem t178970_ok : checkTreeNode 12 85 13 [1,7,0,9,0,11,4,6,12,3,2] [] [] t178970 = true := by
  decide +kernel
def t178969 : CertTree := (.conflictDup 3 5 5 8)
theorem t178969_ok : checkTreeNode 12 85 13 [1,7,0,9,12,11,4,6,0,3,2] [] [] t178969 = true := by
  decide +kernel
def t178968 : CertTree := (.conflictDup 2 4 5 8)
theorem t178968_ok : checkTreeNode 12 85 13 [1,7,12,9,0,11,4,6,0,3,2] [] [] t178968 = true := by
  decide +kernel
def t178967 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t178967_ok : checkTreeNode 12 85 13 [1,7,0,9,0,11,4,6,0,3,2] [12] [] t178967 = true := by
  decide +kernel
def t178966 : CertTree := (.dual 10003 [(476,p 0x4c831439882c418820c2),(953,p 0x44731431882c418820c2)] [])
theorem t178966_ok : checkTreeNode 12 85 13 [1,7,0,9,11,0,4,6,12,3,2] [] [] t178966 = true := by
  decide +kernel
def t178965 : CertTree := (.branch false t198242 [(2,t198243),(8,t198244)])
theorem t178965_ok : checkTreeNode 12 85 13 [1,7,0,9,11,12,4,6,0,3,2] [] [] t178965 = true := by
  dsimp only [t178965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198242_ok,t198243_ok,t198244_ok]
  decide +kernel
def t178964 : CertTree := (.conflictDup 0 3 3 5)
theorem t178964_ok : checkTreeNode 12 85 13 [1,7,12,9,11,0,4,6,0,3,2] [] [] t178964 = true := by
  decide +kernel
def t178963 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t178963_ok : checkTreeNode 12 85 13 [1,7,0,9,11,0,4,6,0,3,2] [12] [] t178963 = true := by
  decide +kernel
def t178962 : CertTree := (.conflictDup 1 3 7 9)
theorem t178962_ok : checkTreeNode 12 85 13 [1,7,11,9,0,0,4,6,12,3,2] [] [] t178962 = true := by
  decide +kernel
def t178961 : CertTree := (.branch false t198239 [(4,t198240),(8,t198241)])
theorem t178961_ok : checkTreeNode 12 85 13 [1,7,11,9,0,12,4,6,0,3,2] [] [] t178961 = true := by
  dsimp only [t178961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198239_ok,t198240_ok,t198241_ok]
  decide +kernel
def t178960 : CertTree := (.branch false t198236 [(5,t198237),(8,t198238)])
theorem t178960_ok : checkTreeNode 12 85 13 [1,7,11,9,12,0,4,6,0,3,2] [] [] t178960 = true := by
  dsimp only [t178960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198236_ok,t198237_ok,t198238_ok]
  decide +kernel
def t178959 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t178959_ok : checkTreeNode 12 85 13 [1,7,11,9,0,0,4,6,0,3,2] [12] [] t178959 = true := by
  decide +kernel
def t178958 : CertTree := (.conflictDup 0 3 8 11)
theorem t178958_ok : checkTreeNode 12 85 13 [1,7,9,0,0,11,4,6,12,3,2] [] [] t178958 = true := by
  decide +kernel
def t178957 : CertTree := (.branch false t198233 [(3,t198234),(8,t198235)])
theorem t178957_ok : checkTreeNode 12 85 13 [1,7,9,0,12,11,4,6,0,3,2] [] [] t178957 = true := by
  dsimp only [t178957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198233_ok,t198234_ok,t198235_ok]
  decide +kernel
def t178956 : CertTree := (.conflictDup 2 4 5 8)
theorem t178956_ok : checkTreeNode 12 85 13 [1,7,9,12,0,11,4,6,0,3,2] [] [] t178956 = true := by
  decide +kernel
def t178955 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t178955_ok : checkTreeNode 12 85 13 [1,7,9,0,0,11,4,6,0,3,2] [12] [] t178955 = true := by
  decide +kernel
def t178954 : CertTree := (.conflictDup 0 3 8 11)
theorem t178954_ok : checkTreeNode 12 85 13 [1,7,9,0,11,0,4,6,12,3,2] [] [] t178954 = true := by
  decide +kernel
def t178953 : CertTree := (.conflictDup 1 3 5 7)
theorem t178953_ok : checkTreeNode 12 85 13 [1,7,9,0,11,12,4,6,0,3,2] [] [] t178953 = true := by
  decide +kernel
def t178952 : CertTree := (.branch false t198230 [(5,t198231),(8,t198232)])
theorem t178952_ok : checkTreeNode 12 85 13 [1,7,9,12,11,0,4,6,0,3,2] [] [] t178952 = true := by
  dsimp only [t178952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198230_ok,t198231_ok,t198232_ok]
  decide +kernel
def t178951 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t178951_ok : checkTreeNode 12 85 13 [1,7,9,0,11,0,4,6,0,3,2] [12] [] t178951 = true := by
  decide +kernel
def t178950 : CertTree := (.conflictDup 0 3 8 11)
theorem t178950_ok : checkTreeNode 12 85 13 [1,7,9,11,0,0,4,6,12,3,2] [] [] t178950 = true := by
  decide +kernel
def t178949 : CertTree := (.conflictDup 1 3 5 7)
theorem t178949_ok : checkTreeNode 12 85 13 [1,7,9,11,0,12,4,6,0,3,2] [] [] t178949 = true := by
  decide +kernel
def t178948 : CertTree := (.branch false t198227 [(5,t198228),(8,t198229)])
theorem t178948_ok : checkTreeNode 12 85 13 [1,7,9,11,12,0,4,6,0,3,2] [] [] t178948 = true := by
  dsimp only [t178948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198227_ok,t198228_ok,t198229_ok]
  decide +kernel
def t178947 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t178947_ok : checkTreeNode 12 85 13 [1,7,9,11,0,0,4,6,0,3,2] [12] [] t178947 = true := by
  decide +kernel
def t178946 : CertTree := (.conflictDup 4 7 8 11)
theorem t178946_ok : checkTreeNode 12 85 13 [1,8,0,0,7,6,4,11,12,3,2] [] [] t178946 = true := by
  decide +kernel
def t178945 : CertTree := (.advance 4 6 t198226)
theorem t178945_ok : checkTreeNode 12 85 13 [1,8,0,12,7,6,4,11,0,3,2] [] [] t178945 = true := by
  dsimp only [t178945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198226_ok]
  decide +kernel
def t178944 : CertTree := (.conflictDup 0 3 5 8)
theorem t178944_ok : checkTreeNode 12 85 13 [1,8,12,0,7,6,4,11,0,3,2] [] [] t178944 = true := by
  decide +kernel
def t178943 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t178943_ok : checkTreeNode 12 85 13 [1,8,0,0,7,6,4,11,0,3,2] [12] [] t178943 = true := by
  decide +kernel
def t178942 : CertTree := (.conflictDup 4 7 8 11)
theorem t178942_ok : checkTreeNode 12 85 13 [1,8,0,11,7,6,4,0,12,3,2] [] [] t178942 = true := by
  decide +kernel
def t178941 : CertTree := (.advance 4 6 t198225)
theorem t178941_ok : checkTreeNode 12 85 13 [1,8,0,11,7,6,4,12,0,3,2] [] [] t178941 = true := by
  dsimp only [t178941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198225_ok]
  decide +kernel
def t178940 : CertTree := (.advance 4 6 t198224)
theorem t178940_ok : checkTreeNode 12 85 13 [1,8,12,11,7,6,4,0,0,3,2] [] [] t178940 = true := by
  dsimp only [t178940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198224_ok]
  decide +kernel
def t178939 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t178939_ok : checkTreeNode 12 85 13 [1,8,0,11,7,6,4,0,0,3,2] [12] [] t178939 = true := by
  decide +kernel
def t178938 : CertTree := (.conflictDup 4 7 8 11)
theorem t178938_ok : checkTreeNode 12 85 13 [1,8,11,0,7,6,4,0,12,3,2] [] [] t178938 = true := by
  decide +kernel
def t178937 : CertTree := (.advance 4 6 t198223)
theorem t178937_ok : checkTreeNode 12 85 13 [1,8,11,0,7,6,4,12,0,3,2] [] [] t178937 = true := by
  dsimp only [t178937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198223_ok]
  decide +kernel
def t178936 : CertTree := (.conflictDup 1 3 3 5)
theorem t178936_ok : checkTreeNode 12 85 13 [1,8,11,12,7,6,4,0,0,3,2] [] [] t178936 = true := by
  decide +kernel
def t178935 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t178935_ok : checkTreeNode 12 85 13 [1,8,11,0,7,6,4,0,0,3,2] [12] [] t178935 = true := by
  decide +kernel
def t146422 : CertTree := (.conflictDup 4 6 7 9)
theorem t146422_ok : checkTreeNode 12 85 12 [1,0,7,0,9,8,4,6,11,3,2] [] [] t146422 = true := by
  decide +kernel
def t146421 : CertTree := (.conflictDup 2 4 5 8)
theorem t146421_ok : checkTreeNode 12 85 12 [1,0,7,11,9,8,4,6,0,3,2] [] [] t146421 = true := by
  decide +kernel
def t146420 : CertTree := (.conflictDup 1 3 5 8)
theorem t146420_ok : checkTreeNode 12 85 12 [1,11,7,0,9,8,4,6,0,3,2] [] [] t146420 = true := by
  decide +kernel
def t146419 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t146419_ok : checkTreeNode 12 85 12 [1,0,7,0,9,8,4,6,0,3,2] [11] [] t146419 = true := by
  decide +kernel
def t146418 : CertTree := (.conflictDup 2 4 8 11)
theorem t146418_ok : checkTreeNode 12 85 12 [1,0,7,9,0,8,4,6,11,3,2] [] [] t146418 = true := by
  decide +kernel
def t146417 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e2526162882)] [])
theorem t146417_ok : checkTreeNode 12 85 12 [1,0,7,9,11,8,4,6,0,3,2] [] [] t146417 = true := by
  decide +kernel
def t146416 : CertTree := (.conflictDup 1 3 5 8)
theorem t146416_ok : checkTreeNode 12 85 12 [1,11,7,9,0,8,4,6,0,3,2] [] [] t146416 = true := by
  decide +kernel
def t146415 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146415_ok : checkTreeNode 12 85 12 [1,0,7,9,0,8,4,6,0,3,2] [11] [] t146415 = true := by
  decide +kernel
def t146414 : CertTree := (.conflictDup 4 6 7 9)
theorem t146414_ok : checkTreeNode 12 85 12 [1,0,7,0,8,9,4,6,11,3,2] [] [] t146414 = true := by
  decide +kernel
def t146413 : CertTree := (.conflictDup 3 5 5 8)
theorem t146413_ok : checkTreeNode 12 85 12 [1,0,7,11,8,9,4,6,0,3,2] [] [] t146413 = true := by
  decide +kernel
def t146412 : CertTree := (.conflictDup 0 3 5 8)
theorem t146412_ok : checkTreeNode 12 85 12 [1,11,7,0,8,9,4,6,0,3,2] [] [] t146412 = true := by
  decide +kernel
def t146411 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t146411_ok : checkTreeNode 12 85 12 [1,0,7,0,8,9,4,6,0,3,2] [11] [] t146411 = true := by
  decide +kernel
def t146410 : CertTree := (.conflictDup 2 4 8 11)
theorem t146410_ok : checkTreeNode 12 85 12 [1,0,7,9,8,0,4,6,11,3,2] [] [] t146410 = true := by
  decide +kernel
def t146409 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e2526162882)] [])
theorem t146409_ok : checkTreeNode 12 85 12 [1,0,7,9,8,11,4,6,0,3,2] [] [] t146409 = true := by
  decide +kernel
def t146408 : CertTree := (.advance 0 2 t179000)
theorem t146408_ok : checkTreeNode 12 85 12 [1,11,7,9,8,0,4,6,0,3,2] [] [] t146408 = true := by
  dsimp only [t146408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179000_ok]
  decide +kernel
def t146407 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t146407_ok : checkTreeNode 12 85 12 [1,0,7,9,8,0,4,6,0,3,2] [11] [] t146407 = true := by
  decide +kernel
def t146406 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146406_ok : checkTreeNode 12 85 12 [1,0,7,8,0,9,4,6,11,3,2] [] [] t146406 = true := by
  decide +kernel
def t146405 : CertTree := (.conflictDup 3 5 5 8)
theorem t146405_ok : checkTreeNode 12 85 12 [1,0,7,8,11,9,4,6,0,3,2] [] [] t146405 = true := by
  decide +kernel
def t146404 : CertTree := (.conflictDup 0 3 5 8)
theorem t146404_ok : checkTreeNode 12 85 12 [1,11,7,8,0,9,4,6,0,3,2] [] [] t146404 = true := by
  decide +kernel
def t146403 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146403_ok : checkTreeNode 12 85 12 [1,0,7,8,0,9,4,6,0,3,2] [11] [] t146403 = true := by
  decide +kernel
def t146402 : CertTree := (.conflictDup 3 5 7 9)
theorem t146402_ok : checkTreeNode 12 85 12 [1,0,7,8,9,0,4,6,11,3,2] [] [] t146402 = true := by
  decide +kernel
def t146401 : CertTree := (.conflictDup 2 4 5 7)
theorem t146401_ok : checkTreeNode 12 85 12 [1,0,7,8,9,11,4,6,0,3,2] [] [] t146401 = true := by
  decide +kernel
def t146400 : CertTree := (.advance 0 2 t178999)
theorem t146400_ok : checkTreeNode 12 85 12 [1,11,7,8,9,0,4,6,0,3,2] [] [] t146400 = true := by
  dsimp only [t146400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178999_ok]
  decide +kernel
def t146399 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t146399_ok : checkTreeNode 12 85 12 [1,0,7,8,9,0,4,6,0,3,2] [11] [] t146399 = true := by
  decide +kernel
def t146398 : CertTree := (.conflictDup 0 3 8 11)
theorem t146398_ok : checkTreeNode 12 85 12 [1,8,7,0,0,0,4,6,11,3,2] [] [] t146398 = true := by
  decide +kernel
def t146397 : CertTree := (.conflictDup 1 3 5 7)
theorem t146397_ok : checkTreeNode 12 85 12 [1,8,7,0,0,11,4,6,0,3,2] [] [] t146397 = true := by
  decide +kernel
def t146396 : CertTree := (.branch false t178995 [(3,t178996),(5,t178997),(8,t178998)])
theorem t146396_ok : checkTreeNode 12 85 12 [1,8,7,0,11,0,4,6,0,3,2] [] [] t146396 = true := by
  dsimp only [t146396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178995_ok,t178996_ok,t178997_ok,t178998_ok]
  decide +kernel
def t146395 : CertTree := (.branch false t178991 [(4,t178992),(5,t178993),(8,t178994)])
theorem t146395_ok : checkTreeNode 12 85 12 [1,8,7,11,0,0,4,6,0,3,2] [] [] t146395 = true := by
  dsimp only [t146395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178991_ok,t178992_ok,t178993_ok,t178994_ok]
  decide +kernel
def t146394 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a278c41852082902),(1,p 0xb96940949c89e68a41842082102),(2,p 0x5cb4a089e68841842082102),(3,p 0xb4a479a2908),(1,p 0x6962108)] [])
theorem t146394_ok : checkTreeNode 12 85 12 [1,8,7,0,0,0,4,6,0,3,2] [11] [] t146394 = true := by
  decide +kernel
def t146393 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t146393_ok : checkTreeNode 12 85 12 [1,7,0,0,0,9,4,6,11,3,2] [] [] t146393 = true := by
  decide +kernel
def t146392 : CertTree := (.branch false t178987 [(2,t178988),(3,t178989),(8,t178990)])
theorem t146392_ok : checkTreeNode 12 85 12 [1,7,0,0,11,9,4,6,0,3,2] [] [] t146392 = true := by
  dsimp only [t146392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178987_ok,t178988_ok,t178989_ok,t178990_ok]
  decide +kernel
def t146391 : CertTree := (.branch false t178983 [(2,t178984),(4,t178985),(8,t178986)])
theorem t146391_ok : checkTreeNode 12 85 12 [1,7,0,11,0,9,4,6,0,3,2] [] [] t146391 = true := by
  dsimp only [t146391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178983_ok,t178984_ok,t178985_ok,t178986_ok]
  decide +kernel
def t146390 : CertTree := (.conflictDup 0 3 5 8)
theorem t146390_ok : checkTreeNode 12 85 12 [1,7,11,0,0,9,4,6,0,3,2] [] [] t146390 = true := by
  decide +kernel
def t146389 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t146389_ok : checkTreeNode 12 85 12 [1,7,0,0,0,9,4,6,0,3,2] [11] [] t146389 = true := by
  decide +kernel
def t146388 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2),(1,p 0x2108)] [])
theorem t146388_ok : checkTreeNode 12 85 12 [1,7,0,0,9,0,4,6,11,3,2] [] [] t146388 = true := by
  decide +kernel
def t146387 : CertTree := (.branch false t178979 [(2,t178980),(3,t178981),(8,t178982)])
theorem t146387_ok : checkTreeNode 12 85 12 [1,7,0,0,9,11,4,6,0,3,2] [] [] t146387 = true := by
  dsimp only [t146387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178979_ok,t178980_ok,t178981_ok,t178982_ok]
  decide +kernel
def t146386 : CertTree := (.branch false t178975 [(2,t178976),(5,t178977),(8,t178978)])
theorem t146386_ok : checkTreeNode 12 85 12 [1,7,0,11,9,0,4,6,0,3,2] [] [] t146386 = true := by
  dsimp only [t146386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178975_ok,t178976_ok,t178977_ok,t178978_ok]
  decide +kernel
def t146385 : CertTree := (.branch false t178971 [(3,t178972),(5,t178973),(8,t178974)])
theorem t146385_ok : checkTreeNode 12 85 12 [1,7,11,0,9,0,4,6,0,3,2] [] [] t146385 = true := by
  dsimp only [t146385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178971_ok,t178972_ok,t178973_ok,t178974_ok]
  decide +kernel
def t146384 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t146384_ok : checkTreeNode 12 85 12 [1,7,0,0,9,0,4,6,0,3,2] [11] [] t146384 = true := by
  decide +kernel
def t146383 : CertTree := (.dual 10000 [(526,p 0x9a239482c418820c2),(1053,p 0x89e294824418820c2)] [])
theorem t146383_ok : checkTreeNode 12 85 12 [1,7,0,9,0,0,4,6,11,3,2] [] [] t146383 = true := by
  decide +kernel
def t146382 : CertTree := (.branch false t178967 [(2,t178968),(4,t178969),(8,t178970)])
theorem t146382_ok : checkTreeNode 12 85 12 [1,7,0,9,0,11,4,6,0,3,2] [] [] t146382 = true := by
  dsimp only [t146382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178967_ok,t178968_ok,t178969_ok,t178970_ok]
  decide +kernel
def t146381 : CertTree := (.branch false t178963 [(2,t178964),(5,t178965),(8,t178966)])
theorem t146381_ok : checkTreeNode 12 85 12 [1,7,0,9,11,0,4,6,0,3,2] [] [] t146381 = true := by
  dsimp only [t146381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178963_ok,t178964_ok,t178965_ok,t178966_ok]
  decide +kernel
def t146380 : CertTree := (.branch false t178959 [(4,t178960),(5,t178961),(8,t178962)])
theorem t146380_ok : checkTreeNode 12 85 12 [1,7,11,9,0,0,4,6,0,3,2] [] [] t146380 = true := by
  dsimp only [t146380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178959_ok,t178960_ok,t178961_ok,t178962_ok]
  decide +kernel
def t146379 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t146379_ok : checkTreeNode 12 85 12 [1,7,0,9,0,0,4,6,0,3,2] [11] [] t146379 = true := by
  decide +kernel
def t146378 : CertTree := (.conflictDup 1 3 8 11)
theorem t146378_ok : checkTreeNode 12 85 12 [1,7,9,0,0,0,4,6,11,3,2] [] [] t146378 = true := by
  decide +kernel
def t146377 : CertTree := (.branch false t178955 [(3,t178956),(4,t178957),(8,t178958)])
theorem t146377_ok : checkTreeNode 12 85 12 [1,7,9,0,0,11,4,6,0,3,2] [] [] t146377 = true := by
  dsimp only [t146377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178955_ok,t178956_ok,t178957_ok,t178958_ok]
  decide +kernel
def t146376 : CertTree := (.branch false t178951 [(3,t178952),(5,t178953),(8,t178954)])
theorem t146376_ok : checkTreeNode 12 85 12 [1,7,9,0,11,0,4,6,0,3,2] [] [] t146376 = true := by
  dsimp only [t146376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178951_ok,t178952_ok,t178953_ok,t178954_ok]
  decide +kernel
def t146375 : CertTree := (.branch false t178947 [(4,t178948),(5,t178949),(8,t178950)])
theorem t146375_ok : checkTreeNode 12 85 12 [1,7,9,11,0,0,4,6,0,3,2] [] [] t146375 = true := by
  dsimp only [t146375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178947_ok,t178948_ok,t178949_ok,t178950_ok]
  decide +kernel
def t146374 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a278c41852082902),(1,p 0xb96940949c89e68a41842082102),(2,p 0x5cb4a089e68841842082102),(3,p 0xb4a479a2908),(1,p 0x6962108)] [])
theorem t146374_ok : checkTreeNode 12 85 12 [1,7,9,0,0,0,4,6,0,3,2] [11] [] t146374 = true := by
  decide +kernel
def t146373 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t146373_ok : checkTreeNode 12 85 12 [1,8,0,0,7,6,4,0,11,3,2] [] [] t146373 = true := by
  decide +kernel
def t146372 : CertTree := (.branch false t178943 [(2,t178944),(3,t178945),(8,t178946)])
theorem t146372_ok : checkTreeNode 12 85 12 [1,8,0,0,7,6,4,11,0,3,2] [] [] t146372 = true := by
  dsimp only [t146372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178943_ok,t178944_ok,t178945_ok,t178946_ok]
  decide +kernel
def t146371 : CertTree := (.branch false t178939 [(2,t178940),(7,t178941),(8,t178942)])
theorem t146371_ok : checkTreeNode 12 85 12 [1,8,0,11,7,6,4,0,0,3,2] [] [] t146371 = true := by
  dsimp only [t146371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178939_ok,t178940_ok,t178941_ok,t178942_ok]
  decide +kernel
def t146370 : CertTree := (.branch false t178935 [(3,t178936),(7,t178937),(8,t178938)])
theorem t146370_ok : checkTreeNode 12 85 12 [1,8,11,0,7,6,4,0,0,3,2] [] [] t146370 = true := by
  dsimp only [t146370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178935_ok,t178936_ok,t178937_ok,t178938_ok]
  decide +kernel
def t146369 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t146369_ok : checkTreeNode 12 85 12 [1,8,0,0,7,6,4,0,0,3,2] [11] [] t146369 = true := by
  decide +kernel
def t106666 : CertTree := (.branch false t146419 [(1,t146420),(3,t146421),(8,t146422)])
theorem t106666_ok : checkTreeNode 12 85 11 [1,0,7,0,9,8,4,6,0,3,2] [] [] t106666 = true := by
  dsimp only [t106666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146419_ok,t146420_ok,t146421_ok,t146422_ok]
  decide +kernel
def t106665 : CertTree := (.branch false t146415 [(1,t146416),(4,t146417),(8,t146418)])
theorem t106665_ok : checkTreeNode 12 85 11 [1,0,7,9,0,8,4,6,0,3,2] [] [] t106665 = true := by
  dsimp only [t106665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146415_ok,t146416_ok,t146417_ok,t146418_ok]
  decide +kernel
def t106664 : CertTree := (.branch false t146411 [(1,t146412),(3,t146413),(8,t146414)])
theorem t106664_ok : checkTreeNode 12 85 11 [1,0,7,0,8,9,4,6,0,3,2] [] [] t106664 = true := by
  dsimp only [t106664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146411_ok,t146412_ok,t146413_ok,t146414_ok]
  decide +kernel
def t106663 : CertTree := (.branch false t146407 [(1,t146408),(5,t146409),(8,t146410)])
theorem t106663_ok : checkTreeNode 12 85 11 [1,0,7,9,8,0,4,6,0,3,2] [] [] t106663 = true := by
  dsimp only [t106663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146407_ok,t146408_ok,t146409_ok,t146410_ok]
  decide +kernel
def t106662 : CertTree := (.branch false t146403 [(1,t146404),(4,t146405),(8,t146406)])
theorem t106662_ok : checkTreeNode 12 85 11 [1,0,7,8,0,9,4,6,0,3,2] [] [] t106662 = true := by
  dsimp only [t106662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146403_ok,t146404_ok,t146405_ok,t146406_ok]
  decide +kernel
def t106661 : CertTree := (.branch false t146399 [(1,t146400),(5,t146401),(8,t146402)])
theorem t106661_ok : checkTreeNode 12 85 11 [1,0,7,8,9,0,4,6,0,3,2] [] [] t106661 = true := by
  dsimp only [t106661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146399_ok,t146400_ok,t146401_ok,t146402_ok]
  decide +kernel
def t106660 : CertTree := (.branch false t146394 [(3,t146395),(4,t146396),(5,t146397),(8,t146398)])
theorem t106660_ok : checkTreeNode 12 85 11 [1,8,7,0,0,0,4,6,0,3,2] [] [] t106660 = true := by
  dsimp only [t106660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146394_ok,t146395_ok,t146396_ok,t146397_ok,t146398_ok]
  decide +kernel
def t106659 : CertTree := (.branch false t146389 [(2,t146390),(3,t146391),(4,t146392),(8,t146393)])
theorem t106659_ok : checkTreeNode 12 85 11 [1,7,0,0,0,9,4,6,0,3,2] [] [] t106659 = true := by
  dsimp only [t106659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146389_ok,t146390_ok,t146391_ok,t146392_ok,t146393_ok]
  decide +kernel
def t106658 : CertTree := (.branch false t146384 [(2,t146385),(3,t146386),(5,t146387),(8,t146388)])
theorem t106658_ok : checkTreeNode 12 85 11 [1,7,0,0,9,0,4,6,0,3,2] [] [] t106658 = true := by
  dsimp only [t106658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146384_ok,t146385_ok,t146386_ok,t146387_ok,t146388_ok]
  decide +kernel
def t106657 : CertTree := (.branch false t146379 [(2,t146380),(4,t146381),(5,t146382),(8,t146383)])
theorem t106657_ok : checkTreeNode 12 85 11 [1,7,0,9,0,0,4,6,0,3,2] [] [] t106657 = true := by
  dsimp only [t106657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146379_ok,t146380_ok,t146381_ok,t146382_ok,t146383_ok]
  decide +kernel
def t106656 : CertTree := (.branch false t146374 [(3,t146375),(4,t146376),(5,t146377),(8,t146378)])
theorem t106656_ok : checkTreeNode 12 85 11 [1,7,9,0,0,0,4,6,0,3,2] [] [] t106656 = true := by
  dsimp only [t106656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146374_ok,t146375_ok,t146376_ok,t146377_ok,t146378_ok]
  decide +kernel
def t106655 : CertTree := (.branch false t146369 [(2,t146370),(3,t146371),(7,t146372),(8,t146373)])
theorem t106655_ok : checkTreeNode 12 85 11 [1,8,0,0,7,6,4,0,0,3,2] [] [] t106655 = true := by
  dsimp only [t106655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146369_ok,t146370_ok,t146371_ok,t146372_ok,t146373_ok]
  decide +kernel
def t68692 : CertTree := (.conflictDup 5 7 8 10)
theorem t68692_ok : checkTreeNode 12 85 10 [1,0,7,0,0,8,4,6,9,3,2] [] [] t68692 = true := by
  decide +kernel
def t68691 : CertTree := (.advance 6 8 t106666)
theorem t68691_ok : checkTreeNode 12 85 10 [1,0,7,0,9,8,4,6,0,3,2] [] [] t68691 = true := by
  dsimp only [t68691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106666_ok]
  decide +kernel
def t68690 : CertTree := (.advance 6 8 t106665)
theorem t68690_ok : checkTreeNode 12 85 10 [1,0,7,9,0,8,4,6,0,3,2] [] [] t68690 = true := by
  dsimp only [t68690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106665_ok]
  decide +kernel
def t68689 : CertTree := (.conflictDup 0 2 6 8)
theorem t68689_ok : checkTreeNode 12 85 10 [1,9,7,0,0,8,4,6,0,3,2] [] [] t68689 = true := by
  decide +kernel
def t68688 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t68688_ok : checkTreeNode 12 85 10 [1,0,7,0,0,8,4,6,0,3,2] [9] [] t68688 = true := by
  decide +kernel
def t68687 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t68687_ok : checkTreeNode 12 85 10 [1,0,7,0,8,0,4,6,9,3,2] [] [] t68687 = true := by
  decide +kernel
def t68686 : CertTree := (.advance 6 8 t106664)
theorem t68686_ok : checkTreeNode 12 85 10 [1,0,7,0,8,9,4,6,0,3,2] [] [] t68686 = true := by
  dsimp only [t68686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106664_ok]
  decide +kernel
def t68685 : CertTree := (.advance 6 8 t106663)
theorem t68685_ok : checkTreeNode 12 85 10 [1,0,7,9,8,0,4,6,0,3,2] [] [] t68685 = true := by
  dsimp only [t68685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106663_ok]
  decide +kernel
def t68684 : CertTree := (.conflictDup 0 2 6 8)
theorem t68684_ok : checkTreeNode 12 85 10 [1,9,7,0,8,0,4,6,0,3,2] [] [] t68684 = true := by
  decide +kernel
def t68683 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t68683_ok : checkTreeNode 12 85 10 [1,0,7,0,8,0,4,6,0,3,2] [9] [] t68683 = true := by
  decide +kernel
def t68682 : CertTree := (.conflictDup 2 4 7 9)
theorem t68682_ok : checkTreeNode 12 85 10 [1,0,7,8,0,0,4,6,9,3,2] [] [] t68682 = true := by
  decide +kernel
def t68681 : CertTree := (.advance 6 8 t106662)
theorem t68681_ok : checkTreeNode 12 85 10 [1,0,7,8,0,9,4,6,0,3,2] [] [] t68681 = true := by
  dsimp only [t68681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106662_ok]
  decide +kernel
def t68680 : CertTree := (.advance 6 8 t106661)
theorem t68680_ok : checkTreeNode 12 85 10 [1,0,7,8,9,0,4,6,0,3,2] [] [] t68680 = true := by
  dsimp only [t68680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106661_ok]
  decide +kernel
def t68679 : CertTree := (.conflictDup 0 2 6 8)
theorem t68679_ok : checkTreeNode 12 85 10 [1,9,7,8,0,0,4,6,0,3,2] [] [] t68679 = true := by
  decide +kernel
def t68678 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t68678_ok : checkTreeNode 12 85 10 [1,0,7,8,0,0,4,6,0,3,2] [9] [] t68678 = true := by
  decide +kernel
def t68677 : CertTree := (.advance 6 8 t106660)
theorem t68677_ok : checkTreeNode 12 85 10 [1,8,7,0,0,0,4,6,0,3,2] [] [] t68677 = true := by
  dsimp only [t68677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106660_ok]
  decide +kernel
def t68676 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t68676_ok : checkTreeNode 12 85 10 [1,7,0,0,0,0,4,6,9,3,2] [] [] t68676 = true := by
  decide +kernel
def t68675 : CertTree := (.advance 6 8 t106659)
theorem t68675_ok : checkTreeNode 12 85 10 [1,7,0,0,0,9,4,6,0,3,2] [] [] t68675 = true := by
  dsimp only [t68675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106659_ok]
  decide +kernel
def t68674 : CertTree := (.advance 6 8 t106658)
theorem t68674_ok : checkTreeNode 12 85 10 [1,7,0,0,9,0,4,6,0,3,2] [] [] t68674 = true := by
  dsimp only [t68674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106658_ok]
  decide +kernel
def t68673 : CertTree := (.advance 6 8 t106657)
theorem t68673_ok : checkTreeNode 12 85 10 [1,7,0,9,0,0,4,6,0,3,2] [] [] t68673 = true := by
  dsimp only [t68673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106657_ok]
  decide +kernel
def t68672 : CertTree := (.advance 6 8 t106656)
theorem t68672_ok : checkTreeNode 12 85 10 [1,7,9,0,0,0,4,6,0,3,2] [] [] t68672 = true := by
  dsimp only [t68672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106656_ok]
  decide +kernel
def t68671 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t68671_ok : checkTreeNode 12 85 10 [1,7,0,0,0,0,4,6,0,3,2] [9] [] t68671 = true := by
  decide +kernel
def t68670 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t68670_ok : checkTreeNode 12 85 10 [1,0,8,0,0,6,4,7,9,3,2] [] [] t68670 = true := by
  decide +kernel
def t68669 : CertTree := (.dual 9998 [(714,p 0x5cb4a05a4e2d261492911c83162882),(715,p 0x10840a1082),(1428,p 0xa1082)] [])
theorem t68669_ok : checkTreeNode 12 85 10 [1,0,8,0,9,6,4,7,0,3,2] [] [] t68669 = true := by
  decide +kernel
def t68668 : CertTree := (.conflictDup 2 4 5 8)
theorem t68668_ok : checkTreeNode 12 85 10 [1,0,8,9,0,6,4,7,0,3,2] [] [] t68668 = true := by
  decide +kernel
def t68667 : CertTree := (.conflictDup 1 3 5 8)
theorem t68667_ok : checkTreeNode 12 85 10 [1,9,8,0,0,6,4,7,0,3,2] [] [] t68667 = true := by
  decide +kernel
def t68666 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t68666_ok : checkTreeNode 12 85 10 [1,0,8,0,0,6,4,7,0,3,2] [9] [] t68666 = true := by
  decide +kernel
def t68665 : CertTree := (.dual 10006 [(455,p 0x2e5a0e2d061282884107962882),(1818,p 0x842048a1082),(1363,p 0x842038a1082)] [])
theorem t68665_ok : checkTreeNode 12 85 10 [1,0,0,8,7,6,4,0,9,3,2] [] [] t68665 = true := by
  decide +kernel
def t68664 : CertTree := (.conflictDup 4 6 6 8)
theorem t68664_ok : checkTreeNode 12 85 10 [1,0,0,8,7,6,4,9,0,3,2] [] [] t68664 = true := by
  decide +kernel
def t68663 : CertTree := (.conflictDup 2 4 4 7)
theorem t68663_ok : checkTreeNode 12 85 10 [1,0,9,8,7,6,4,0,0,3,2] [] [] t68663 = true := by
  decide +kernel
def t68662 : CertTree := (.conflictDup 0 2 5 7)
theorem t68662_ok : checkTreeNode 12 85 10 [1,9,0,8,7,6,4,0,0,3,2] [] [] t68662 = true := by
  decide +kernel
def t68661 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t68661_ok : checkTreeNode 12 85 10 [1,0,0,8,7,6,4,0,0,3,2] [9] [] t68661 = true := by
  decide +kernel
def t68660 : CertTree := (.dual 20 [(1,p 0x2e5a0e2d0612828f1c83162882),(1,p 0x10840b10830a1082),(5,p 0x421010840a1082)] [])
theorem t68660_ok : checkTreeNode 12 85 10 [1,0,8,0,7,6,4,0,9,3,2] [] [] t68660 = true := by
  decide +kernel
def t68659 : CertTree := (.conflictDup 4 6 6 8)
theorem t68659_ok : checkTreeNode 12 85 10 [1,0,8,0,7,6,4,9,0,3,2] [] [] t68659 = true := by
  decide +kernel
def t68658 : CertTree := (.conflictDup 2 4 4 7)
theorem t68658_ok : checkTreeNode 12 85 10 [1,0,8,9,7,6,4,0,0,3,2] [] [] t68658 = true := by
  decide +kernel
def t68657 : CertTree := (.conflictDup 0 2 5 7)
theorem t68657_ok : checkTreeNode 12 85 10 [1,9,8,0,7,6,4,0,0,3,2] [] [] t68657 = true := by
  decide +kernel
def t68656 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t68656_ok : checkTreeNode 12 85 10 [1,0,8,0,7,6,4,0,0,3,2] [9] [] t68656 = true := by
  decide +kernel
def t68655 : CertTree := (.advance 5 7 t106655)
theorem t68655_ok : checkTreeNode 12 85 10 [1,8,0,0,7,6,4,0,0,3,2] [] [] t68655 = true := by
  dsimp only [t68655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106655_ok]
  decide +kernel
def t36819 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t36819_ok : checkTreeNode 12 85 9 [1,0,7,0,0,0,4,6,8,3,2] [] [] t36819 = true := by
  decide +kernel
def t36818 : CertTree := (.branch false t68688 [(1,t68689),(3,t68690),(4,t68691),(8,t68692)])
theorem t36818_ok : checkTreeNode 12 85 9 [1,0,7,0,0,8,4,6,0,3,2] [] [] t36818 = true := by
  dsimp only [t36818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68688_ok,t68689_ok,t68690_ok,t68691_ok,t68692_ok]
  decide +kernel
def t36817 : CertTree := (.branch false t68683 [(1,t68684),(3,t68685),(5,t68686),(8,t68687)])
theorem t36817_ok : checkTreeNode 12 85 9 [1,0,7,0,8,0,4,6,0,3,2] [] [] t36817 = true := by
  dsimp only [t36817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68683_ok,t68684_ok,t68685_ok,t68686_ok,t68687_ok]
  decide +kernel
def t36816 : CertTree := (.branch false t68678 [(1,t68679),(4,t68680),(5,t68681),(8,t68682)])
theorem t36816_ok : checkTreeNode 12 85 9 [1,0,7,8,0,0,4,6,0,3,2] [] [] t36816 = true := by
  dsimp only [t36816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68678_ok,t68679_ok,t68680_ok,t68681_ok,t68682_ok]
  decide +kernel
def t36815 : CertTree := (.advance 0 2 t68677)
theorem t36815_ok : checkTreeNode 12 85 9 [1,8,7,0,0,0,4,6,0,3,2] [] [] t36815 = true := by
  dsimp only [t36815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68677_ok]
  decide +kernel
def t36814 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t36814_ok : checkTreeNode 12 85 9 [1,0,7,0,0,0,4,6,0,3,2] [8] [] t36814 = true := by
  decide +kernel
def t36813 : CertTree := (.branch false t68671 [(2,t68672),(3,t68673),(4,t68674),(5,t68675),(8,t68676)])
theorem t36813_ok : checkTreeNode 12 85 9 [1,7,0,0,0,0,4,6,0,3,2] [] [] t36813 = true := by
  dsimp only [t36813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68671_ok,t68672_ok,t68673_ok,t68674_ok,t68675_ok,t68676_ok]
  decide +kernel
def t36812 : CertTree := (.conflictDup 6 8 8 10)
theorem t36812_ok : checkTreeNode 12 85 9 [1,0,0,0,0,6,4,7,8,3,2] [] [] t36812 = true := by
  decide +kernel
def t36811 : CertTree := (.dual 10004 [(556,p 0xb96940b49c5a4c2d252279a3082),(277,p 0x172d281a48e1882),(556,p 0x1238a1082),(1111,p 0x38a1082)] [])
theorem t36811_ok : checkTreeNode 12 85 9 [1,0,0,0,8,6,4,7,0,3,2] [] [] t36811 = true := by
  decide +kernel
def t36810 : CertTree := (.dual 10000 [(667,p 0xb96940b49c5a4c4482907962882),(166,p 0xb96940b49c5a4c4472904922082),(167,p 0x529438a1082),(1500,p 0x38a1082),(167,p 0xa1082)] [])
theorem t36810_ok : checkTreeNode 12 85 9 [1,0,0,8,0,6,4,7,0,3,2] [] [] t36810 = true := by
  decide +kernel
def t36809 : CertTree := (.branch false t68666 [(1,t68667),(3,t68668),(4,t68669),(8,t68670)])
theorem t36809_ok : checkTreeNode 12 85 9 [1,0,8,0,0,6,4,7,0,3,2] [] [] t36809 = true := by
  dsimp only [t36809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68666_ok,t68667_ok,t68668_ok,t68669_ok,t68670_ok]
  decide +kernel
def t36808 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c44f2c418820c2),(3334,p 0x59218c6),(833,p 0x18c6)] [])
theorem t36808_ok : checkTreeNode 12 85 9 [1,8,0,0,0,6,4,7,0,3,2] [] [] t36808 = true := by
  decide +kernel
def t36807 : CertTree := (.dual 48 [(2,p 0x172d2816938949889e6962882),(1,p 0xb96940949c79a5922082),(2,p 0x5cb4a079a4922082),(3,p 0xb4a469638e1882),(1,p 0xb10840a1082)] [])
theorem t36807_ok : checkTreeNode 12 85 9 [1,0,0,0,0,6,4,7,0,3,2] [8] [] t36807 = true := by
  decide +kernel
def t36806 : CertTree := (.conflictDup 4 6 8 11)
theorem t36806_ok : checkTreeNode 12 85 9 [1,0,0,0,7,6,4,0,8,3,2] [] [] t36806 = true := by
  decide +kernel
def t36805 : CertTree := (.dual 10004 [(556,p 0xb96940b49c5a4c2d252279a3082),(277,p 0x172d281a48e1882),(556,p 0x1238a1082),(1111,p 0x38a1082)] [])
theorem t36805_ok : checkTreeNode 12 85 9 [1,0,0,0,7,6,4,8,0,3,2] [] [] t36805 = true := by
  decide +kernel
def t36804 : CertTree := (.branch false t68661 [(1,t68662),(2,t68663),(7,t68664),(8,t68665)])
theorem t36804_ok : checkTreeNode 12 85 9 [1,0,0,8,7,6,4,0,0,3,2] [] [] t36804 = true := by
  dsimp only [t36804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68661_ok,t68662_ok,t68663_ok,t68664_ok,t68665_ok]
  decide +kernel
def t36803 : CertTree := (.branch false t68656 [(1,t68657),(3,t68658),(7,t68659),(8,t68660)])
theorem t36803_ok : checkTreeNode 12 85 9 [1,0,8,0,7,6,4,0,0,3,2] [] [] t36803 = true := by
  dsimp only [t36803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68656_ok,t68657_ok,t68658_ok,t68659_ok,t68660_ok]
  decide +kernel
def t36802 : CertTree := (.advance 0 2 t68655)
theorem t36802_ok : checkTreeNode 12 85 9 [1,8,0,0,7,6,4,0,0,3,2] [] [] t36802 = true := by
  dsimp only [t36802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68655_ok]
  decide +kernel
def t36801 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c21051e6962882),(1,p 0xbae4a0e21061a5922082),(2,p 0xbae420e21061a4922082),(3,p 0x5d121071638e1882),(1,p 0x421010840a1082)] [])
theorem t36801_ok : checkTreeNode 12 85 9 [1,0,0,0,7,6,4,0,0,3,2] [8] [] t36801 = true := by
  decide +kernel
def t18568 : CertTree := (.branch false t36814 [(1,t36815),(3,t36816),(4,t36817),(5,t36818),(8,t36819)])
theorem t18568_ok : checkTreeNode 12 85 8 [1,0,7,0,0,0,4,6,0,3,2] [] [] t18568 = true := by
  dsimp only [t18568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36814_ok,t36815_ok,t36816_ok,t36817_ok,t36818_ok,t36819_ok]
  decide +kernel
def t18567 : CertTree := (.advance 0 2 t36813)
theorem t18567_ok : checkTreeNode 12 85 8 [1,7,0,0,0,0,4,6,0,3,2] [] [] t18567 = true := by
  dsimp only [t18567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36813_ok]
  decide +kernel
def t18566 : CertTree := (.dual 48 [(2,p 0x2e5a502d272689e6962882),(1,p 0x2e5a5025272279a5922082),(2,p 0x172d282279a4922082),(3,p 0x2d291e69638e1882),(1,p 0x34b10840a1082)] [])
theorem t18566_ok : checkTreeNode 12 85 8 [1,0,0,0,0,0,4,6,0,3,2] [7] [] t18566 = true := by
  decide +kernel
def t18565 : CertTree := (.conflictDup 5 7 8 10)
theorem t18565_ok : checkTreeNode 12 85 8 [1,0,0,0,0,6,4,0,7,3,2] [] [] t18565 = true := by
  decide +kernel
def t18564 : CertTree := (.branch false t36807 [(1,t36808),(2,t36809),(3,t36810),(4,t36811),(8,t36812)])
theorem t18564_ok : checkTreeNode 12 85 8 [1,0,0,0,0,6,4,7,0,3,2] [] [] t18564 = true := by
  dsimp only [t18564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36807_ok,t36808_ok,t36809_ok,t36810_ok,t36811_ok,t36812_ok]
  decide +kernel
def t18563 : CertTree := (.branch false t36801 [(1,t36802),(2,t36803),(3,t36804),(7,t36805),(8,t36806)])
theorem t18563_ok : checkTreeNode 12 85 8 [1,0,0,0,7,6,4,0,0,3,2] [] [] t18563 = true := by
  dsimp only [t18563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36801_ok,t36802_ok,t36803_ok,t36804_ok,t36805_ok,t36806_ok]
  decide +kernel
end Pure12L85
