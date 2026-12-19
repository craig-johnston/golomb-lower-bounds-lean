import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t188447 : CertTree := (.conflictDup 3 6 8 11)
theorem t188447_ok : checkTreeNode 12 85 14 [1,6,11,12,8,2,0,3,13,4,5] [] [] t188447 = true := by
  decide +kernel
def t188446 : CertTree := (.conflictDup 0 3 5 8)
theorem t188446_ok : checkTreeNode 12 85 14 [1,6,11,12,8,2,13,3,0,4,5] [] [] t188446 = true := by
  decide +kernel
def t188445 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188445_ok : checkTreeNode 12 85 14 [1,6,11,12,8,2,0,3,0,4,5] [13] [] t188445 = true := by
  decide +kernel
def t161478 : CertTree := (.conflictDup 3 6 8 11)
theorem t161478_ok : checkTreeNode 12 85 13 [1,6,0,11,8,2,0,3,12,4,5] [] [] t161478 = true := by
  decide +kernel
def t161477 : CertTree := (.dual 34 [(2,p 0x172d2816938a498524a34618830c2),(1,p 0x5cb4a0524e34518828c2)] [])
theorem t161477_ok : checkTreeNode 12 85 13 [1,6,0,11,8,2,12,3,0,4,5] [] [] t161477 = true := by
  decide +kernel
def t161476 : CertTree := (.conflictDup 0 3 3 5)
theorem t161476_ok : checkTreeNode 12 85 13 [1,6,12,11,8,2,0,3,0,4,5] [] [] t161476 = true := by
  decide +kernel
def t161475 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161475_ok : checkTreeNode 12 85 13 [1,6,0,11,8,2,0,3,0,4,5] [12] [] t161475 = true := by
  decide +kernel
def t161474 : CertTree := (.dual 5 [(1,p 0x44839839ca34420c2104)] [])
theorem t161474_ok : checkTreeNode 12 85 13 [1,6,11,0,8,2,0,3,12,4,5] [] [] t161474 = true := by
  decide +kernel
def t161473 : CertTree := (.conflictDup 1 3 5 8)
theorem t161473_ok : checkTreeNode 12 85 13 [1,6,11,0,8,2,12,3,0,4,5] [] [] t161473 = true := by
  decide +kernel
def t161472 : CertTree := (.branch false t188445 [(6,t188446),(8,t188447)])
theorem t161472_ok : checkTreeNode 12 85 13 [1,6,11,12,8,2,0,3,0,4,5] [] [] t161472 = true := by
  dsimp only [t161472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188445_ok,t188446_ok,t188447_ok]
  decide +kernel
def t161471 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161471_ok : checkTreeNode 12 85 13 [1,6,11,0,8,2,0,3,0,4,5] [12] [] t161471 = true := by
  decide +kernel
def t123244 : CertTree := (.conflictDup 0 3 7 9)
theorem t123244_ok : checkTreeNode 12 85 12 [1,7,6,0,10,2,0,3,11,4,5] [] [] t123244 = true := by
  decide +kernel
def t123243 : CertTree := (.conflictDup 0 3 6 8)
theorem t123243_ok : checkTreeNode 12 85 12 [1,7,6,0,10,2,11,3,0,4,5] [] [] t123243 = true := by
  decide +kernel
def t123242 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t123242_ok : checkTreeNode 12 85 12 [1,7,6,11,10,2,0,3,0,4,5] [] [] t123242 = true := by
  decide +kernel
def t123241 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t123241_ok : checkTreeNode 12 85 12 [1,7,6,0,10,2,0,3,0,4,5] [11] [] t123241 = true := by
  decide +kernel
def t123240 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t123240_ok : checkTreeNode 12 85 12 [1,6,0,0,8,2,0,3,11,4,5] [] [] t123240 = true := by
  decide +kernel
def t123239 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692913c618830c2)] [])
theorem t123239_ok : checkTreeNode 12 85 12 [1,6,0,0,8,2,11,3,0,4,5] [] [] t123239 = true := by
  decide +kernel
def t123238 : CertTree := (.branch false t161475 [(2,t161476),(6,t161477),(8,t161478)])
theorem t123238_ok : checkTreeNode 12 85 12 [1,6,0,11,8,2,0,3,0,4,5] [] [] t123238 = true := by
  dsimp only [t123238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161475_ok,t161476_ok,t161477_ok,t161478_ok]
  decide +kernel
def t123237 : CertTree := (.branch false t161471 [(3,t161472),(6,t161473),(8,t161474)])
theorem t123237_ok : checkTreeNode 12 85 12 [1,6,11,0,8,2,0,3,0,4,5] [] [] t123237 = true := by
  dsimp only [t123237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161471_ok,t161472_ok,t161473_ok,t161474_ok]
  decide +kernel
def t123236 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123236_ok : checkTreeNode 12 85 12 [1,6,0,0,8,2,0,3,0,4,5] [11] [] t123236 = true := by
  decide +kernel
def t123235 : CertTree := (.conflictDup 0 3 8 10)
theorem t123235_ok : checkTreeNode 12 85 12 [1,6,8,0,10,2,0,3,11,4,5] [] [] t123235 = true := by
  decide +kernel
def t123234 : CertTree := (.conflictDup 1 3 6 8)
theorem t123234_ok : checkTreeNode 12 85 12 [1,6,8,0,10,2,11,3,0,4,5] [] [] t123234 = true := by
  decide +kernel
def t123233 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t123233_ok : checkTreeNode 12 85 12 [1,6,8,11,10,2,0,3,0,4,5] [] [] t123233 = true := by
  decide +kernel
def t123232 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t123232_ok : checkTreeNode 12 85 12 [1,6,8,0,10,2,0,3,0,4,5] [11] [] t123232 = true := by
  decide +kernel
def t123231 : CertTree := (.conflictDup 0 3 8 10)
theorem t123231_ok : checkTreeNode 12 85 12 [1,6,8,10,0,2,0,3,11,4,5] [] [] t123231 = true := by
  decide +kernel
def t123230 : CertTree := (.conflictDup 1 3 6 8)
theorem t123230_ok : checkTreeNode 12 85 12 [1,6,8,10,0,2,11,3,0,4,5] [] [] t123230 = true := by
  decide +kernel
def t123229 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t123229_ok : checkTreeNode 12 85 12 [1,6,8,10,11,2,0,3,0,4,5] [] [] t123229 = true := by
  decide +kernel
def t123228 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t123228_ok : checkTreeNode 12 85 12 [1,6,8,10,0,2,0,3,0,4,5] [11] [] t123228 = true := by
  decide +kernel
def t86299 : CertTree := (.conflictDup 0 3 8 10)
theorem t86299_ok : checkTreeNode 12 85 11 [1,7,6,0,0,2,0,3,10,4,5] [] [] t86299 = true := by
  decide +kernel
def t86298 : CertTree := (.conflictDup 1 3 6 8)
theorem t86298_ok : checkTreeNode 12 85 11 [1,7,6,0,0,2,10,3,0,4,5] [] [] t86298 = true := by
  decide +kernel
def t86297 : CertTree := (.branch false t123241 [(3,t123242),(6,t123243),(8,t123244)])
theorem t86297_ok : checkTreeNode 12 85 11 [1,7,6,0,10,2,0,3,0,4,5] [] [] t86297 = true := by
  dsimp only [t86297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123241_ok,t123242_ok,t123243_ok,t123244_ok]
  decide +kernel
def t86296 : CertTree := (.dual 9995 [(370,p 0x5cb4a0b96731120a40e51862883142),(1111,p 0xb94941120e61a3148)] [])
theorem t86296_ok : checkTreeNode 12 85 11 [1,7,6,10,0,2,0,3,0,4,5] [] [] t86296 = true := by
  decide +kernel
def t86295 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t86295_ok : checkTreeNode 12 85 11 [1,7,6,0,0,2,0,3,0,4,5] [10] [] t86295 = true := by
  decide +kernel
def t86294 : CertTree := (.branch false t123236 [(2,t123237),(3,t123238),(6,t123239),(8,t123240)])
theorem t86294_ok : checkTreeNode 12 85 11 [1,6,0,0,8,2,0,3,0,4,5] [] [] t86294 = true := by
  dsimp only [t86294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123236_ok,t123237_ok,t123238_ok,t123239_ok,t123240_ok]
  decide +kernel
def t86293 : CertTree := (.conflictDup 1 3 8 10)
theorem t86293_ok : checkTreeNode 12 85 11 [1,6,8,0,0,2,0,3,10,4,5] [] [] t86293 = true := by
  decide +kernel
def t86292 : CertTree := (.conflictDup 0 3 5 8)
theorem t86292_ok : checkTreeNode 12 85 11 [1,6,8,0,0,2,10,3,0,4,5] [] [] t86292 = true := by
  decide +kernel
def t86291 : CertTree := (.branch false t123232 [(3,t123233),(6,t123234),(8,t123235)])
theorem t86291_ok : checkTreeNode 12 85 11 [1,6,8,0,10,2,0,3,0,4,5] [] [] t86291 = true := by
  dsimp only [t86291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123232_ok,t123233_ok,t123234_ok,t123235_ok]
  decide +kernel
def t86290 : CertTree := (.branch false t123228 [(4,t123229),(6,t123230),(8,t123231)])
theorem t86290_ok : checkTreeNode 12 85 11 [1,6,8,10,0,2,0,3,0,4,5] [] [] t86290 = true := by
  dsimp only [t86290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123228_ok,t123229_ok,t123230_ok,t123231_ok]
  decide +kernel
def t86289 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t86289_ok : checkTreeNode 12 85 11 [1,6,8,0,0,2,0,3,0,4,5] [10] [] t86289 = true := by
  decide +kernel
def t50442 : CertTree := (.branch false t86295 [(3,t86296),(4,t86297),(6,t86298),(8,t86299)])
theorem t50442_ok : checkTreeNode 12 85 10 [1,7,6,0,0,2,0,3,0,4,5] [] [] t50442 = true := by
  dsimp only [t50442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86295_ok,t86296_ok,t86297_ok,t86298_ok,t86299_ok]
  decide +kernel
def t50441 : CertTree := (.advance 4 6 t86294)
theorem t50441_ok : checkTreeNode 12 85 10 [1,6,0,0,8,2,0,3,0,4,5] [] [] t50441 = true := by
  dsimp only [t50441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86294_ok]
  decide +kernel
def t50440 : CertTree := (.branch false t86289 [(3,t86290),(4,t86291),(6,t86292),(8,t86293)])
theorem t50440_ok : checkTreeNode 12 85 10 [1,6,8,0,0,2,0,3,0,4,5] [] [] t50440 = true := by
  dsimp only [t50440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86289_ok,t86290_ok,t86291_ok,t86292_ok,t86293_ok]
  decide +kernel
def t26255 : CertTree := (.advance 9 11 t50442)
theorem t26255_ok : checkTreeNode 12 85 9 [1,7,6,0,0,2,0,3,0,4,5] [] [] t26255 = true := by
  dsimp only [t26255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50442_ok]
  decide +kernel
def t26254 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t26254_ok : checkTreeNode 12 85 9 [1,6,0,0,0,2,0,3,8,4,5] [] [] t26254 = true := by
  decide +kernel
def t26253 : CertTree := (.dual 40 [(1,p 0xb96940b49c5a4c4d13c618830c2),(3,p 0xb96940949c4a4c44d24418820c2),(3,p 0x4a523491c318818c2)] [])
theorem t26253_ok : checkTreeNode 12 85 9 [1,6,0,0,0,2,8,3,0,4,5] [] [] t26253 = true := by
  decide +kernel
def t26252 : CertTree := (.advance 9 11 t50441)
theorem t26252_ok : checkTreeNode 12 85 9 [1,6,0,0,8,2,0,3,0,4,5] [] [] t26252 = true := by
  dsimp only [t26252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50441_ok]
  decide +kernel
def t26251 : CertTree := (.dual 10003 [(417,p 0xb9694172ce622414834618830c2),(833,p 0xb96941120e61e314824418820c2)] [])
theorem t26251_ok : checkTreeNode 12 85 9 [1,6,0,8,0,2,0,3,0,4,5] [] [] t26251 = true := by
  decide +kernel
def t26250 : CertTree := (.advance 9 11 t50440)
theorem t26250_ok : checkTreeNode 12 85 9 [1,6,8,0,0,2,0,3,0,4,5] [] [] t26250 = true := by
  dsimp only [t26250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50440_ok]
  decide +kernel
def t26249 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t26249_ok : checkTreeNode 12 85 9 [1,6,0,0,0,2,0,3,0,4,5] [8] [] t26249 = true := by
  decide +kernel
def t12971 : CertTree := (.dual 48 [(2,p 0x2e49cc44f1883162882),(1,p 0x2641cc3cd1483122082),(2,p 0x2241cc3cd1083122082),(3,p 0x88e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t12971_ok : checkTreeNode 12 85 8 [1,0,6,0,0,2,0,3,7,4,5] [] [] t12971 = true := by
  decide +kernel
def t12970 : CertTree := (.conflictDup 5 7 9 11)
theorem t12970_ok : checkTreeNode 12 85 8 [1,0,6,0,0,2,7,3,0,4,5] [] [] t12970 = true := by
  decide +kernel
def t12969 : CertTree := (.conflictDup 4 6 9 11)
theorem t12969_ok : checkTreeNode 12 85 8 [1,0,6,0,7,2,0,3,0,4,5] [] [] t12969 = true := by
  decide +kernel
def t12968 : CertTree := (.dual 10000 [(238,p 0xb9694172ce622414820a31a3082),(1111,p 0x5cb4a0890730f18a4122082),(159,p 0x5494a0890730d18a4122082)] [])
theorem t12968_ok : checkTreeNode 12 85 8 [1,0,6,7,0,2,0,3,0,4,5] [] [] t12968 = true := by
  decide +kernel
def t12967 : CertTree := (.advance 0 2 t26255)
theorem t12967_ok : checkTreeNode 12 85 8 [1,7,6,0,0,2,0,3,0,4,5] [] [] t12967 = true := by
  dsimp only [t12967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26255_ok]
  decide +kernel
def t12966 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t12966_ok : checkTreeNode 12 85 8 [1,0,6,0,0,2,0,3,0,4,5] [7] [] t12966 = true := by
  decide +kernel
def t12965 : CertTree := (.branch false t26249 [(2,t26250),(3,t26251),(4,t26252),(6,t26253),(8,t26254)])
theorem t12965_ok : checkTreeNode 12 85 8 [1,6,0,0,0,2,0,3,0,4,5] [] [] t12965 = true := by
  dsimp only [t12965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26249_ok,t26250_ok,t26251_ok,t26252_ok,t26253_ok,t26254_ok]
  decide +kernel
def t5669 : CertTree := (.conflictDup 7 9 9 11)
theorem t5669_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,0,3,6,4,5] [] [] t5669 = true := by
  decide +kernel
def t5668 : CertTree := (.conflictDup 6 8 9 11)
theorem t5668_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,6,3,0,4,5] [] [] t5668 = true := by
  decide +kernel
def t5667 : CertTree := (.dual 50 [(2,p 0x172d282641cc20e51a6962882),(6,p 0x172d282241cc20e51a58e1882),(5,p 0xa1082)] [])
theorem t5667_ok : checkTreeNode 12 85 7 [1,0,0,0,6,2,0,3,0,4,5] [] [] t5667 = true := by
  decide +kernel
def t5666 : CertTree := (.dual 10005 [(227,p 0x172d282a51cc44829069a3082),(228,p 0x172d282a51cc4482906922082),(909,p 0x172d282241cc3c62904922082)] [])
theorem t5666_ok : checkTreeNode 12 85 7 [1,0,0,6,0,2,0,3,0,4,5] [] [] t5666 = true := by
  decide +kernel
def t5665 : CertTree := (.branch false t12966 [(1,t12967),(3,t12968),(4,t12969),(6,t12970),(8,t12971)])
theorem t5665_ok : checkTreeNode 12 85 7 [1,0,6,0,0,2,0,3,0,4,5] [] [] t5665 = true := by
  dsimp only [t5665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12966_ok,t12967_ok,t12968_ok,t12969_ok,t12970_ok,t12971_ok]
  decide +kernel
def t5664 : CertTree := (.advance 0 2 t12965)
theorem t5664_ok : checkTreeNode 12 85 7 [1,6,0,0,0,2,0,3,0,4,5] [] [] t5664 = true := by
  dsimp only [t5664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12965_ok]
  decide +kernel
def t5663 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t5663_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,0,3,0,4,5] [6] [] t5663 = true := by
  decide +kernel
def t2061 : CertTree := (.branch false t5663 [(1,t5664),(2,t5665),(3,t5666),(4,t5667),(6,t5668),(8,t5669)])
theorem t2061_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,0,3,0,4,5] [] [] t2061 = true := by
  dsimp only [t2061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5663_ok,t5664_ok,t5665_ok,t5666_ok,t5667_ok,t5668_ok,t5669_ok]
  decide +kernel
def t2060 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05c939889e6962882),(1,p 0xb96b50b5a45ad04c839879a5922082),(2,p 0xb96b50b5a45ad044839879a4922082),(3,p 0x5cb5a85ad244739869638e1882),(1,p 0x172d6a0e738b10840a1082),(15,p 0x5ad6)] [])
theorem t2060_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,0,3,5,4,0] [] [] t2060 = true := by
  decide +kernel
def t2059 : CertTree := (.dual 6 [(1,p 0x2e5ad45cb4a089a4922082)] [])
theorem t2059_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,5,3,0,4,0] [] [] t2059 = true := by
  decide +kernel
def t2058 : CertTree := (.dual 6 [(1,p 0xb96b5172d282241cc20e51a4922082)] [])
theorem t2058_ok : checkTreeNode 12 85 6 [1,0,0,0,5,2,0,3,0,4,0] [] [] t2058 = true := by
  decide +kernel
def t2057 : CertTree := (.dual 6 [(1,p 0xb96b5172d282241cc4462904922082)] [])
theorem t2057_ok : checkTreeNode 12 85 6 [1,0,0,5,0,2,0,3,0,4,0] [] [] t2057 = true := by
  decide +kernel
def t2056 : CertTree := (.dual 6 [(1,p 0xb96b5172d282241cc44d1083122082)] [])
theorem t2056_ok : checkTreeNode 12 85 6 [1,0,5,0,0,2,0,3,0,4,0] [] [] t2056 = true := by
  decide +kernel
def t2055 : CertTree := (.dual 6 [(1,p 0xb96b5172d282241cc44d24418820c2)] [])
theorem t2055_ok : checkTreeNode 12 85 6 [1,5,0,0,0,2,0,3,0,4,0] [] [] t2055 = true := by
  decide +kernel
def t2054 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505c939889e6962882),(1,p 0x172d6a2e5a504c839879a5922082),(2,p 0x172d6a2e5a5044839879a4922082),(3,p 0x5cb5a85a5244739869638e1882),(1,p 0x172d6a0e738b10840a1082),(15,p 0x5ad6)] [])
theorem t2054_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,0,3,0,4,0] [5] [] t2054 = true := by
  decide +kernel
def t589 : CertTree := (.branch false t2054 [(1,t2055),(2,t2056),(3,t2057),(4,t2058),(6,t2059),(8,t2060),(10,t2061)])
theorem t589_ok : checkTreeNode 12 85 5 [1,0,0,0,0,2,0,3,0,4,0] [] [] t589 = true := by
  dsimp only [t589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2054_ok,t2055_ok,t2056_ok,t2057_ok,t2058_ok,t2059_ok,t2060_ok,t2061_ok]
  decide +kernel
def t588 : CertTree := (.dual 10003 [(357,p 0x175cb5245a905c939889a5922082),(1072,p 0x175cb5245a904c839879a5922082),(357,p 0x2e529418a50a1082),(357,p 0x2e529414a50a1082)] [])
theorem t588_ok : checkTreeNode 12 85 5 [1,0,0,0,0,2,0,3,4,0,0] [] [] t588 = true := by
  decide +kernel
def t587 : CertTree := (.dual 10005 [(110,p 0x175d72d2816938b498aa689e3882),(74,p 0x175d72d2816938b498aa679e3882),(111,p 0x175d72d2816938b498aa279e3882),(92,p 0x175d72d2816938b49889e6922082),(129,p 0x175d72d2814938a49879e4922082),(792,p 0x175cb4a47924921882),(128,p 0x2eb94948b10840a1082),(332,p 0xbae525210840a1082),(129,p 0x2e5a9410840a1082),(3609,p 0x5ad6)] [])
theorem t587_ok : checkTreeNode 12 85 5 [1,0,0,0,0,2,4,3,0,0,0] [] [] t587 = true := by
  decide +kernel
def t586 : CertTree := (.dual 9998 [(294,p 0x175d72d282e51cc28e52279a3082),(294,p 0x175d72d282a49cc24e51e69a3082),(294,p 0x175d725282239cc1ce51a38e1882),(294,p 0x175d725281e39cc1ce51a38e1882),(883,p 0x175c94a438a1082),(882,p 0x2e5294)] [])
theorem t586_ok : checkTreeNode 12 85 5 [1,0,0,0,4,2,0,3,0,0,0] [] [] t586 = true := by
  decide +kernel
end Pure12L85
