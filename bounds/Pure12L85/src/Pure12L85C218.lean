import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210958 : CertTree := (.conflictDup 5 7 8 11)
theorem t210958_ok : checkTreeNode 12 85 18 [1,5,9,16,8,4,17,2,11,7,3] [] [] t210958 = true := by
  decide +kernel
def t210957 : CertTree := (.dual 48 [(2,p 0xb92730839439c8),(1,p 0x4c839839ca),(2,p 0x44839839ca),(3,p 0x2239cc),(1,p 0x39ce)] [])
theorem t210957_ok : checkTreeNode 12 85 18 [1,5,9,16,8,4,0,2,11,7,3] [17] [] t210957 = true := by
  decide +kernel
def t210318 : CertTree := (.conflictDup 6 8 8 10)
theorem t210318_ok : checkTreeNode 12 85 17 [1,5,9,0,8,4,16,2,11,7,3] [] [] t210318 = true := by
  decide +kernel
def t210317 : CertTree := (.branch false t210957 [(6,t210958)])
theorem t210317_ok : checkTreeNode 12 85 17 [1,5,9,16,8,4,0,2,11,7,3] [] [] t210317 = true := by
  dsimp only [t210317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210957_ok,t210958_ok]
  decide +kernel
def t210316 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t210316_ok : checkTreeNode 12 85 17 [1,5,9,0,8,4,0,2,11,7,3] [16] [] t210316 = true := by
  decide +kernel
def t208646 : CertTree := (.branch false t210316 [(3,t210317),(6,t210318)])
theorem t208646_ok : checkTreeNode 12 85 16 [1,5,9,0,8,4,0,2,11,7,3] [] [] t208646 = true := by
  dsimp only [t208646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210316_ok,t210317_ok,t210318_ok]
  decide +kernel
def t202957 : CertTree := (.advance 0 3 t208646)
theorem t202957_ok : checkTreeNode 12 85 15 [1,5,9,0,8,4,0,2,11,7,3] [] [] t202957 = true := by
  dsimp only [t202957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208646_ok]
  decide +kernel
def t202956 : CertTree := (.conflictDup 0 4 7 11)
theorem t202956_ok : checkTreeNode 12 85 15 [1,5,12,8,0,4,9,2,14,7,3] [] [] t202956 = true := by
  decide +kernel
def t202955 : CertTree := (.conflictDup 0 3 4 6)
theorem t202955_ok : checkTreeNode 12 85 15 [1,5,12,8,14,4,9,2,0,7,3] [] [] t202955 = true := by
  decide +kernel
def t202954 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t202954_ok : checkTreeNode 12 85 15 [1,5,12,8,0,4,9,2,0,7,3] [14] [] t202954 = true := by
  decide +kernel
def t189826 : CertTree := (.advance 1 3 t202957)
theorem t189826_ok : checkTreeNode 12 85 14 [1,5,9,0,8,4,0,2,11,7,3] [] [] t189826 = true := by
  dsimp only [t189826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202957_ok]
  decide +kernel
def t189825 : CertTree := (.branch false t202954 [(4,t202955),(8,t202956)])
theorem t189825_ok : checkTreeNode 12 85 14 [1,5,12,8,0,4,9,2,0,7,3] [] [] t189825 = true := by
  dsimp only [t189825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202954_ok,t202955_ok,t202956_ok]
  decide +kernel
def t189824 : CertTree := (.conflictDup 1 3 6 8)
theorem t189824_ok : checkTreeNode 12 85 14 [1,5,10,0,8,4,13,2,7,11,3] [] [] t189824 = true := by
  decide +kernel
def t189823 : CertTree := (.conflictDup 3 5 8 11)
theorem t189823_ok : checkTreeNode 12 85 14 [1,5,10,13,8,4,0,2,7,11,3] [] [] t189823 = true := by
  decide +kernel
def t189822 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t189822_ok : checkTreeNode 12 85 14 [1,5,10,0,8,4,0,2,7,11,3] [13] [] t189822 = true := by
  decide +kernel
def t163649 : CertTree := (.advance 7 9 t189826)
theorem t163649_ok : checkTreeNode 12 85 13 [1,5,9,0,8,4,0,2,11,7,3] [] [] t163649 = true := by
  dsimp only [t163649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189826_ok]
  decide +kernel
def t163648 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t163648_ok : checkTreeNode 12 85 13 [1,5,0,8,0,4,9,2,12,7,3] [] [] t163648 = true := by
  decide +kernel
def t163647 : CertTree := (.dual 12 [(1,p 0xb96940b49c5a4c34618830c2)] [])
theorem t163647_ok : checkTreeNode 12 85 13 [1,5,0,8,12,4,9,2,0,7,3] [] [] t163647 = true := by
  decide +kernel
def t163646 : CertTree := (.advance 5 7 t189825)
theorem t163646_ok : checkTreeNode 12 85 13 [1,5,12,8,0,4,9,2,0,7,3] [] [] t163646 = true := by
  dsimp only [t163646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189825_ok]
  decide +kernel
def t163645 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t163645_ok : checkTreeNode 12 85 13 [1,5,0,8,0,4,9,2,0,7,3] [12] [] t163645 = true := by
  decide +kernel
def t163644 : CertTree := (.branch false t189822 [(3,t189823),(6,t189824)])
theorem t163644_ok : checkTreeNode 12 85 13 [1,5,10,0,8,4,0,2,7,11,3] [] [] t163644 = true := by
  dsimp only [t163644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189822_ok,t189823_ok,t189824_ok]
  decide +kernel
def t126090 : CertTree := (.conflictDup 0 3 7 9)
theorem t126090_ok : checkTreeNode 12 85 12 [1,7,5,0,10,4,0,2,11,6,3] [] [] t126090 = true := by
  decide +kernel
def t126089 : CertTree := (.conflictDup 0 3 6 8)
theorem t126089_ok : checkTreeNode 12 85 12 [1,7,5,0,10,4,11,2,0,6,3] [] [] t126089 = true := by
  decide +kernel
def t126088 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t126088_ok : checkTreeNode 12 85 12 [1,7,5,11,10,4,0,2,0,6,3] [] [] t126088 = true := by
  decide +kernel
def t126087 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t126087_ok : checkTreeNode 12 85 12 [1,7,5,0,10,4,0,2,0,6,3] [11] [] t126087 = true := by
  decide +kernel
def t126086 : CertTree := (.conflictDup 1 4 7 11)
theorem t126086_ok : checkTreeNode 12 85 12 [1,7,5,10,0,4,0,2,11,6,3] [] [] t126086 = true := by
  decide +kernel
def t126085 : CertTree := (.conflictDup 0 3 6 8)
theorem t126085_ok : checkTreeNode 12 85 12 [1,7,5,10,0,4,11,2,0,6,3] [] [] t126085 = true := by
  decide +kernel
def t126084 : CertTree := (.conflictDup 2 4 4 6)
theorem t126084_ok : checkTreeNode 12 85 12 [1,7,5,10,11,4,0,2,0,6,3] [] [] t126084 = true := by
  decide +kernel
def t126083 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t126083_ok : checkTreeNode 12 85 12 [1,7,5,10,0,4,0,2,0,6,3] [11] [] t126083 = true := by
  decide +kernel
def t126082 : CertTree := (.conflictDup 3 6 8 11)
theorem t126082_ok : checkTreeNode 12 85 12 [1,5,0,9,8,4,0,2,11,7,3] [] [] t126082 = true := by
  decide +kernel
def t126081 : CertTree := (.conflictDup 3 5 5 8)
theorem t126081_ok : checkTreeNode 12 85 12 [1,5,0,9,8,4,11,2,0,7,3] [] [] t126081 = true := by
  decide +kernel
def t126080 : CertTree := (.conflictDup 0 3 3 5)
theorem t126080_ok : checkTreeNode 12 85 12 [1,5,11,9,8,4,0,2,0,7,3] [] [] t126080 = true := by
  decide +kernel
def t126079 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126079_ok : checkTreeNode 12 85 12 [1,5,0,9,8,4,0,2,0,7,3] [11] [] t126079 = true := by
  decide +kernel
def t126078 : CertTree := (.advance 4 6 t163649)
theorem t126078_ok : checkTreeNode 12 85 12 [1,5,9,0,8,4,0,2,11,7,3] [] [] t126078 = true := by
  dsimp only [t126078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163649_ok]
  decide +kernel
def t126077 : CertTree := (.conflictDup 0 3 5 7)
theorem t126077_ok : checkTreeNode 12 85 12 [1,5,9,0,8,4,11,2,0,7,3] [] [] t126077 = true := by
  decide +kernel
def t126076 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t126076_ok : checkTreeNode 12 85 12 [1,5,9,11,8,4,0,2,0,7,3] [] [] t126076 = true := by
  decide +kernel
def t126075 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t126075_ok : checkTreeNode 12 85 12 [1,5,9,0,8,4,0,2,0,7,3] [11] [] t126075 = true := by
  decide +kernel
def t126074 : CertTree := (.branch false t163645 [(2,t163646),(4,t163647),(8,t163648)])
theorem t126074_ok : checkTreeNode 12 85 12 [1,5,0,8,0,4,9,2,0,7,3] [] [] t126074 = true := by
  dsimp only [t126074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163645_ok,t163646_ok,t163647_ok,t163648_ok]
  decide +kernel
def t126073 : CertTree := (.conflictDup 3 6 8 11)
theorem t126073_ok : checkTreeNode 12 85 12 [1,5,0,8,9,4,0,2,11,7,3] [] [] t126073 = true := by
  decide +kernel
def t126072 : CertTree := (.conflictDup 4 6 6 8)
theorem t126072_ok : checkTreeNode 12 85 12 [1,5,0,8,9,4,11,2,0,7,3] [] [] t126072 = true := by
  decide +kernel
def t126071 : CertTree := (.conflictDup 0 3 3 5)
theorem t126071_ok : checkTreeNode 12 85 12 [1,5,11,8,9,4,0,2,0,7,3] [] [] t126071 = true := by
  decide +kernel
def t126070 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126070_ok : checkTreeNode 12 85 12 [1,5,0,8,9,4,0,2,0,7,3] [11] [] t126070 = true := by
  decide +kernel
def t126069 : CertTree := (.conflictDup 0 4 7 11)
theorem t126069_ok : checkTreeNode 12 85 12 [1,5,9,8,0,4,0,2,11,7,3] [] [] t126069 = true := by
  decide +kernel
def t126068 : CertTree := (.conflictDup 2 4 5 8)
theorem t126068_ok : checkTreeNode 12 85 12 [1,5,9,8,0,4,11,2,0,7,3] [] [] t126068 = true := by
  decide +kernel
def t126067 : CertTree := (.conflictDup 0 3 4 6)
theorem t126067_ok : checkTreeNode 12 85 12 [1,5,9,8,11,4,0,2,0,7,3] [] [] t126067 = true := by
  decide +kernel
def t126066 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t126066_ok : checkTreeNode 12 85 12 [1,5,9,8,0,4,0,2,0,7,3] [11] [] t126066 = true := by
  decide +kernel
def t126065 : CertTree := (.conflictDup 0 4 7 11)
theorem t126065_ok : checkTreeNode 12 85 12 [1,5,8,9,0,4,0,2,11,7,3] [] [] t126065 = true := by
  decide +kernel
def t126064 : CertTree := (.conflictDup 1 3 6 8)
theorem t126064_ok : checkTreeNode 12 85 12 [1,5,8,9,0,4,11,2,0,7,3] [] [] t126064 = true := by
  decide +kernel
def t126063 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t126063_ok : checkTreeNode 12 85 12 [1,5,8,9,11,4,0,2,0,7,3] [] [] t126063 = true := by
  decide +kernel
def t126062 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t126062_ok : checkTreeNode 12 85 12 [1,5,8,9,0,4,0,2,0,7,3] [11] [] t126062 = true := by
  decide +kernel
def t126061 : CertTree := (.conflictDup 3 5 8 10)
theorem t126061_ok : checkTreeNode 12 85 12 [1,5,0,10,8,4,0,2,7,11,3] [] [] t126061 = true := by
  decide +kernel
def t126060 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t126060_ok : checkTreeNode 12 85 12 [1,5,0,10,8,4,11,2,7,0,3] [] [] t126060 = true := by
  decide +kernel
def t126059 : CertTree := (.dual 9998 [(1136,p 0x5cb5245a904c939841ca),(455,p 0x172d491e39cc),(454,p 0x2e5292)] [])
theorem t126059_ok : checkTreeNode 12 85 12 [1,5,11,10,8,4,0,2,7,0,3] [] [] t126059 = true := by
  decide +kernel
def t126058 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t126058_ok : checkTreeNode 12 85 12 [1,5,0,10,8,4,0,2,7,0,3] [11] [] t126058 = true := by
  decide +kernel
def t126057 : CertTree := (.advance 4 6 t163644)
theorem t126057_ok : checkTreeNode 12 85 12 [1,5,10,0,8,4,0,2,7,11,3] [] [] t126057 = true := by
  dsimp only [t126057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163644_ok]
  decide +kernel
def t126056 : CertTree := (.conflictDup 1 3 5 7)
theorem t126056_ok : checkTreeNode 12 85 12 [1,5,10,0,8,4,11,2,7,0,3] [] [] t126056 = true := by
  decide +kernel
def t126055 : CertTree := (.dual 9998 [(1136,p 0x5cb5245a904c939841ca),(455,p 0x172d491e39cc),(454,p 0x2e5292)] [])
theorem t126055_ok : checkTreeNode 12 85 12 [1,5,10,11,8,4,0,2,7,0,3] [] [] t126055 = true := by
  decide +kernel
def t126054 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t126054_ok : checkTreeNode 12 85 12 [1,5,10,0,8,4,0,2,7,0,3] [11] [] t126054 = true := by
  decide +kernel
def t89100 : CertTree := (.conflictDup 1 3 7 9)
theorem t89100_ok : checkTreeNode 12 85 11 [1,7,5,0,0,4,0,2,10,6,3] [] [] t89100 = true := by
  decide +kernel
def t89099 : CertTree := (.conflictDup 1 3 6 8)
theorem t89099_ok : checkTreeNode 12 85 11 [1,7,5,0,0,4,10,2,0,6,3] [] [] t89099 = true := by
  decide +kernel
def t89098 : CertTree := (.branch false t126087 [(3,t126088),(6,t126089),(8,t126090)])
theorem t89098_ok : checkTreeNode 12 85 11 [1,7,5,0,10,4,0,2,0,6,3] [] [] t89098 = true := by
  dsimp only [t89098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126087_ok,t126088_ok,t126089_ok,t126090_ok]
  decide +kernel
def t89097 : CertTree := (.branch false t126083 [(4,t126084),(6,t126085),(8,t126086)])
theorem t89097_ok : checkTreeNode 12 85 11 [1,7,5,10,0,4,0,2,0,6,3] [] [] t89097 = true := by
  dsimp only [t89097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126083_ok,t126084_ok,t126085_ok,t126086_ok]
  decide +kernel
def t89096 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t89096_ok : checkTreeNode 12 85 11 [1,7,5,0,0,4,0,2,0,6,3] [10] [] t89096 = true := by
  decide +kernel
def t89095 : CertTree := (.branch false t126079 [(2,t126080),(6,t126081),(8,t126082)])
theorem t89095_ok : checkTreeNode 12 85 11 [1,5,0,9,8,4,0,2,0,7,3] [] [] t89095 = true := by
  dsimp only [t89095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126079_ok,t126080_ok,t126081_ok,t126082_ok]
  decide +kernel
def t89094 : CertTree := (.branch false t126075 [(3,t126076),(6,t126077),(8,t126078)])
theorem t89094_ok : checkTreeNode 12 85 11 [1,5,9,0,8,4,0,2,0,7,3] [] [] t89094 = true := by
  dsimp only [t89094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126075_ok,t126076_ok,t126077_ok,t126078_ok]
  decide +kernel
def t89093 : CertTree := (.advance 6 8 t126074)
theorem t89093_ok : checkTreeNode 12 85 11 [1,5,0,8,0,4,9,2,0,7,3] [] [] t89093 = true := by
  dsimp only [t89093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126074_ok]
  decide +kernel
def t89092 : CertTree := (.branch false t126070 [(2,t126071),(6,t126072),(8,t126073)])
theorem t89092_ok : checkTreeNode 12 85 11 [1,5,0,8,9,4,0,2,0,7,3] [] [] t89092 = true := by
  dsimp only [t89092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126070_ok,t126071_ok,t126072_ok,t126073_ok]
  decide +kernel
def t89091 : CertTree := (.branch false t126066 [(4,t126067),(6,t126068),(8,t126069)])
theorem t89091_ok : checkTreeNode 12 85 11 [1,5,9,8,0,4,0,2,0,7,3] [] [] t89091 = true := by
  dsimp only [t89091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126066_ok,t126067_ok,t126068_ok,t126069_ok]
  decide +kernel
def t89090 : CertTree := (.branch false t126062 [(4,t126063),(6,t126064),(8,t126065)])
theorem t89090_ok : checkTreeNode 12 85 11 [1,5,8,9,0,4,0,2,0,7,3] [] [] t89090 = true := by
  dsimp only [t89090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126062_ok,t126063_ok,t126064_ok,t126065_ok]
  decide +kernel
def t89089 : CertTree := (.dual 4 [(1,p 0x890730d24318818c2)] [])
theorem t89089_ok : checkTreeNode 12 85 11 [1,5,0,0,8,4,0,2,7,10,3] [] [] t89089 = true := by
  decide +kernel
def t89088 : CertTree := (.conflictDup 4 6 6 8)
theorem t89088_ok : checkTreeNode 12 85 11 [1,5,0,0,8,4,10,2,7,0,3] [] [] t89088 = true := by
  decide +kernel
def t89087 : CertTree := (.branch false t126058 [(2,t126059),(6,t126060),(9,t126061)])
theorem t89087_ok : checkTreeNode 12 85 11 [1,5,0,10,8,4,0,2,7,0,3] [] [] t89087 = true := by
  dsimp only [t89087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126058_ok,t126059_ok,t126060_ok,t126061_ok]
  decide +kernel
def t89086 : CertTree := (.branch false t126054 [(3,t126055),(6,t126056),(9,t126057)])
theorem t89086_ok : checkTreeNode 12 85 11 [1,5,10,0,8,4,0,2,7,0,3] [] [] t89086 = true := by
  dsimp only [t89086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126054_ok,t126055_ok,t126056_ok,t126057_ok]
  decide +kernel
def t89085 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t89085_ok : checkTreeNode 12 85 11 [1,5,0,0,8,4,0,2,7,0,3] [10] [] t89085 = true := by
  decide +kernel
def t89084 : CertTree := (.conflictDup 7 9 9 11)
theorem t89084_ok : checkTreeNode 12 85 11 [1,5,0,8,7,4,0,2,10,9,3] [] [] t89084 = true := by
  decide +kernel
def t89083 : CertTree := (.conflictDup 6 8 9 11)
theorem t89083_ok : checkTreeNode 12 85 11 [1,5,0,8,7,4,10,2,0,9,3] [] [] t89083 = true := by
  decide +kernel
def t89082 : CertTree := (.conflictDup 1 3 3 5)
theorem t89082_ok : checkTreeNode 12 85 11 [1,5,10,8,7,4,0,2,0,9,3] [] [] t89082 = true := by
  decide +kernel
def t89081 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t89081_ok : checkTreeNode 12 85 11 [1,5,0,8,7,4,0,2,0,9,3] [10] [] t89081 = true := by
  decide +kernel
def t89080 : CertTree := (.conflictDup 7 9 9 11)
theorem t89080_ok : checkTreeNode 12 85 11 [1,5,8,0,7,4,0,2,10,9,3] [] [] t89080 = true := by
  decide +kernel
def t89079 : CertTree := (.conflictDup 6 8 9 11)
theorem t89079_ok : checkTreeNode 12 85 11 [1,5,8,0,7,4,10,2,0,9,3] [] [] t89079 = true := by
  decide +kernel
def t89078 : CertTree := (.dual 10000 [(714,p 0x2e5a5044839841ca),(1429,p 0x1529282241cc)] [])
theorem t89078_ok : checkTreeNode 12 85 11 [1,5,8,10,7,4,0,2,0,9,3] [] [] t89078 = true := by
  decide +kernel
def t89077 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t89077_ok : checkTreeNode 12 85 11 [1,5,8,0,7,4,0,2,0,9,3] [10] [] t89077 = true := by
  decide +kernel
def t89076 : CertTree := (.conflictDup 3 6 7 10)
theorem t89076_ok : checkTreeNode 12 85 11 [1,5,0,7,9,4,0,2,10,8,3] [] [] t89076 = true := by
  decide +kernel
def t89075 : CertTree := (.conflictDup 3 5 5 8)
theorem t89075_ok : checkTreeNode 12 85 11 [1,5,0,7,9,4,10,2,0,8,3] [] [] t89075 = true := by
  decide +kernel
def t89074 : CertTree := (.conflictDup 0 3 3 5)
theorem t89074_ok : checkTreeNode 12 85 11 [1,5,10,7,9,4,0,2,0,8,3] [] [] t89074 = true := by
  decide +kernel
def t89073 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t89073_ok : checkTreeNode 12 85 11 [1,5,0,7,9,4,0,2,0,8,3] [10] [] t89073 = true := by
  decide +kernel
def t89072 : CertTree := (.conflictDup 1 4 8 11)
theorem t89072_ok : checkTreeNode 12 85 11 [1,5,9,7,0,4,0,2,10,8,3] [] [] t89072 = true := by
  decide +kernel
def t89071 : CertTree := (.conflictDup 2 4 5 8)
theorem t89071_ok : checkTreeNode 12 85 11 [1,5,9,7,0,4,10,2,0,8,3] [] [] t89071 = true := by
  decide +kernel
def t89070 : CertTree := (.conflictDup 1 3 4 6)
theorem t89070_ok : checkTreeNode 12 85 11 [1,5,9,7,10,4,0,2,0,8,3] [] [] t89070 = true := by
  decide +kernel
def t89069 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t89069_ok : checkTreeNode 12 85 11 [1,5,9,7,0,4,0,2,0,8,3] [10] [] t89069 = true := by
  decide +kernel
def t89068 : CertTree := (.conflictDup 3 6 8 10)
theorem t89068_ok : checkTreeNode 12 85 11 [1,5,0,7,8,4,0,2,9,10,3] [] [] t89068 = true := by
  decide +kernel
def t89067 : CertTree := (.conflictDup 4 6 6 8)
theorem t89067_ok : checkTreeNode 12 85 11 [1,5,0,7,8,4,10,2,9,0,3] [] [] t89067 = true := by
  decide +kernel
def t89066 : CertTree := (.conflictDup 1 3 3 5)
theorem t89066_ok : checkTreeNode 12 85 11 [1,5,10,7,8,4,0,2,9,0,3] [] [] t89066 = true := by
  decide +kernel
def t89065 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t89065_ok : checkTreeNode 12 85 11 [1,5,0,7,8,4,0,2,9,0,3] [10] [] t89065 = true := by
  decide +kernel
def t89064 : CertTree := (.conflictDup 1 4 8 11)
theorem t89064_ok : checkTreeNode 12 85 11 [1,5,7,9,0,4,0,2,10,8,3] [] [] t89064 = true := by
  decide +kernel
def t89063 : CertTree := (.conflictDup 1 3 6 8)
theorem t89063_ok : checkTreeNode 12 85 11 [1,5,7,9,0,4,10,2,0,8,3] [] [] t89063 = true := by
  decide +kernel
def t89062 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t89062_ok : checkTreeNode 12 85 11 [1,5,7,9,10,4,0,2,0,8,3] [] [] t89062 = true := by
  decide +kernel
def t89061 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t89061_ok : checkTreeNode 12 85 11 [1,5,7,9,0,4,0,2,0,8,3] [10] [] t89061 = true := by
  decide +kernel
def t53063 : CertTree := (.branch false t89096 [(3,t89097),(4,t89098),(6,t89099),(8,t89100)])
theorem t53063_ok : checkTreeNode 12 85 10 [1,7,5,0,0,4,0,2,0,6,3] [] [] t53063 = true := by
  dsimp only [t53063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89096_ok,t89097_ok,t89098_ok,t89099_ok,t89100_ok]
  decide +kernel
def t53062 : CertTree := (.conflictDup 1 3 9 11)
theorem t53062_ok : checkTreeNode 12 85 10 [1,7,5,0,6,4,0,2,0,9,3] [] [] t53062 = true := by
  decide +kernel
def t53061 : CertTree := (.dual 10001 [(667,p 0xb96a48b520b92730939468c41852082902),(333,p 0xb96a48b520992730839468c41852082902),(2667,p 0x5294)] [])
theorem t53061_ok : checkTreeNode 12 85 10 [1,7,5,0,6,4,0,2,9,0,3] [] [] t53061 = true := by
  decide +kernel
def t53060 : CertTree := (.conflictDup 0 3 5 7)
theorem t53060_ok : checkTreeNode 12 85 10 [1,7,5,0,6,4,9,2,0,0,3] [] [] t53060 = true := by
  decide +kernel
def t53059 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t53059_ok : checkTreeNode 12 85 10 [1,7,5,9,6,4,0,2,0,0,3] [] [] t53059 = true := by
  decide +kernel
def t53058 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t53058_ok : checkTreeNode 12 85 10 [1,7,5,0,6,4,0,2,0,0,3] [9] [] t53058 = true := by
  decide +kernel
def t53057 : CertTree := (.dual 4 [(1,p 0x890730d24318818c2)] [])
theorem t53057_ok : checkTreeNode 12 85 10 [1,5,0,0,8,4,0,2,9,7,3] [] [] t53057 = true := by
  decide +kernel
def t53056 : CertTree := (.dual 10 [(1,p 0x2e5a502d2712930d2c418820c2),(3,p 0x1218c6)] [])
theorem t53056_ok : checkTreeNode 12 85 10 [1,5,0,0,8,4,9,2,0,7,3] [] [] t53056 = true := by
  decide +kernel
def t53055 : CertTree := (.advance 9 11 t89095)
theorem t53055_ok : checkTreeNode 12 85 10 [1,5,0,9,8,4,0,2,0,7,3] [] [] t53055 = true := by
  dsimp only [t53055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89095_ok]
  decide +kernel
def t53054 : CertTree := (.advance 9 11 t89094)
theorem t53054_ok : checkTreeNode 12 85 10 [1,5,9,0,8,4,0,2,0,7,3] [] [] t53054 = true := by
  dsimp only [t53054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89094_ok]
  decide +kernel
def t53053 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t53053_ok : checkTreeNode 12 85 10 [1,5,0,0,8,4,0,2,0,7,3] [9] [] t53053 = true := by
  decide +kernel
def t53052 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2),(2,p 0x294a)] [])
theorem t53052_ok : checkTreeNode 12 85 10 [1,5,0,8,0,4,0,2,9,7,3] [] [] t53052 = true := by
  decide +kernel
def t53051 : CertTree := (.advance 9 11 t89093)
theorem t53051_ok : checkTreeNode 12 85 10 [1,5,0,8,0,4,9,2,0,7,3] [] [] t53051 = true := by
  dsimp only [t53051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89093_ok]
  decide +kernel
def t53050 : CertTree := (.advance 9 11 t89092)
theorem t53050_ok : checkTreeNode 12 85 10 [1,5,0,8,9,4,0,2,0,7,3] [] [] t53050 = true := by
  dsimp only [t53050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89092_ok]
  decide +kernel
def t53049 : CertTree := (.advance 9 11 t89091)
theorem t53049_ok : checkTreeNode 12 85 10 [1,5,9,8,0,4,0,2,0,7,3] [] [] t53049 = true := by
  dsimp only [t53049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89091_ok]
  decide +kernel
def t53048 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t53048_ok : checkTreeNode 12 85 10 [1,5,0,8,0,4,0,2,0,7,3] [9] [] t53048 = true := by
  decide +kernel
def t53047 : CertTree := (.dual 10002 [(1429,p 0x1120e61e68841842082102),(1428,p 0xf1ce61a2108)] [])
theorem t53047_ok : checkTreeNode 12 85 10 [1,5,8,0,0,4,0,2,9,7,3] [] [] t53047 = true := by
  decide +kernel
def t53046 : CertTree := (.conflictDup 1 3 5 7)
theorem t53046_ok : checkTreeNode 12 85 10 [1,5,8,0,0,4,9,2,0,7,3] [] [] t53046 = true := by
  decide +kernel
def t53045 : CertTree := (.conflictDup 1 3 4 6)
theorem t53045_ok : checkTreeNode 12 85 10 [1,5,8,0,9,4,0,2,0,7,3] [] [] t53045 = true := by
  decide +kernel
def t53044 : CertTree := (.advance 9 11 t89090)
theorem t53044_ok : checkTreeNode 12 85 10 [1,5,8,9,0,4,0,2,0,7,3] [] [] t53044 = true := by
  dsimp only [t53044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89090_ok]
  decide +kernel
def t53043 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t53043_ok : checkTreeNode 12 85 10 [1,5,8,0,0,4,0,2,0,7,3] [9] [] t53043 = true := by
  decide +kernel
def t53042 : CertTree := (.branch false t89085 [(2,t89086),(3,t89087),(6,t89088),(9,t89089)])
theorem t53042_ok : checkTreeNode 12 85 10 [1,5,0,0,8,4,0,2,7,0,3] [] [] t53042 = true := by
  dsimp only [t53042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89085_ok,t89086_ok,t89087_ok,t89088_ok,t89089_ok]
  decide +kernel
def t53041 : CertTree := (.dual 4 [(1,p 0x890730d24318818c2)] [])
theorem t53041_ok : checkTreeNode 12 85 10 [1,5,0,0,7,4,0,2,8,9,3] [] [] t53041 = true := by
  decide +kernel
def t53040 : CertTree := (.conflictDup 4 6 6 8)
theorem t53040_ok : checkTreeNode 12 85 10 [1,5,0,0,7,4,9,2,8,0,3] [] [] t53040 = true := by
  decide +kernel
def t53039 : CertTree := (.dual 9998 [(278,p 0xb96a48b520b94730939441c834618830c2),(555,p 0xb96a48b520a92730939439c834618830c2),(3611,p 0x5294)] [])
theorem t53039_ok : checkTreeNode 12 85 10 [1,5,0,9,7,4,0,2,8,0,3] [] [] t53039 = true := by
  decide +kernel
def t53038 : CertTree := (.dual 8 [(1,p 0xb96a48b520992730839468c41842082102),(2,p 0x5294)] [])
theorem t53038_ok : checkTreeNode 12 85 10 [1,5,9,0,7,4,0,2,8,0,3] [] [] t53038 = true := by
  decide +kernel
def t53037 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t53037_ok : checkTreeNode 12 85 10 [1,5,0,0,7,4,0,2,8,0,3] [9] [] t53037 = true := by
  decide +kernel
def t53036 : CertTree := (.branch false t89081 [(2,t89082),(6,t89083),(8,t89084)])
theorem t53036_ok : checkTreeNode 12 85 10 [1,5,0,8,7,4,0,2,0,9,3] [] [] t53036 = true := by
  dsimp only [t53036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89081_ok,t89082_ok,t89083_ok,t89084_ok]
  decide +kernel
def t53035 : CertTree := (.conflictDup 4 6 7 9)
theorem t53035_ok : checkTreeNode 12 85 10 [1,5,0,8,7,4,0,2,9,0,3] [] [] t53035 = true := by
  decide +kernel
def t53034 : CertTree := (.conflictDup 4 6 6 8)
theorem t53034_ok : checkTreeNode 12 85 10 [1,5,0,8,7,4,9,2,0,0,3] [] [] t53034 = true := by
  decide +kernel
def t53033 : CertTree := (.conflictDup 0 3 3 5)
theorem t53033_ok : checkTreeNode 12 85 10 [1,5,9,8,7,4,0,2,0,0,3] [] [] t53033 = true := by
  decide +kernel
def t53032 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t53032_ok : checkTreeNode 12 85 10 [1,5,0,8,7,4,0,2,0,0,3] [9] [] t53032 = true := by
  decide +kernel
def t53031 : CertTree := (.branch false t89077 [(3,t89078),(6,t89079),(8,t89080)])
theorem t53031_ok : checkTreeNode 12 85 10 [1,5,8,0,7,4,0,2,0,9,3] [] [] t53031 = true := by
  dsimp only [t53031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89077_ok,t89078_ok,t89079_ok,t89080_ok]
  decide +kernel
def t53030 : CertTree := (.conflictDup 4 6 7 9)
theorem t53030_ok : checkTreeNode 12 85 10 [1,5,8,0,7,4,0,2,9,0,3] [] [] t53030 = true := by
  decide +kernel
def t53029 : CertTree := (.conflictDup 4 6 6 8)
theorem t53029_ok : checkTreeNode 12 85 10 [1,5,8,0,7,4,9,2,0,0,3] [] [] t53029 = true := by
  decide +kernel
def t53028 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t53028_ok : checkTreeNode 12 85 10 [1,5,8,9,7,4,0,2,0,0,3] [] [] t53028 = true := by
  decide +kernel
def t53027 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t53027_ok : checkTreeNode 12 85 10 [1,5,8,0,7,4,0,2,0,0,3] [9] [] t53027 = true := by
  decide +kernel
def t53026 : CertTree := (.conflictDup 7 9 9 11)
theorem t53026_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,0,2,9,8,3] [] [] t53026 = true := by
  decide +kernel
def t53025 : CertTree := (.conflictDup 6 8 9 11)
theorem t53025_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,9,2,0,8,3] [] [] t53025 = true := by
  decide +kernel
def t53024 : CertTree := (.branch false t89073 [(2,t89074),(6,t89075),(8,t89076)])
theorem t53024_ok : checkTreeNode 12 85 10 [1,5,0,7,9,4,0,2,0,8,3] [] [] t53024 = true := by
  dsimp only [t53024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89073_ok,t89074_ok,t89075_ok,t89076_ok]
  decide +kernel
def t53023 : CertTree := (.branch false t89069 [(4,t89070),(6,t89071),(8,t89072)])
theorem t53023_ok : checkTreeNode 12 85 10 [1,5,9,7,0,4,0,2,0,8,3] [] [] t53023 = true := by
  dsimp only [t53023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89069_ok,t89070_ok,t89071_ok,t89072_ok]
  decide +kernel
def t53022 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t53022_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,0,2,0,8,3] [9] [] t53022 = true := by
  decide +kernel
def t53021 : CertTree := (.conflictDup 4 6 9 11)
theorem t53021_ok : checkTreeNode 12 85 10 [1,5,0,7,8,4,0,2,0,9,3] [] [] t53021 = true := by
  decide +kernel
def t53020 : CertTree := (.branch false t89065 [(2,t89066),(6,t89067),(9,t89068)])
theorem t53020_ok : checkTreeNode 12 85 10 [1,5,0,7,8,4,0,2,9,0,3] [] [] t53020 = true := by
  dsimp only [t53020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89065_ok,t89066_ok,t89067_ok,t89068_ok]
  decide +kernel
def t53019 : CertTree := (.conflictDup 3 5 5 8)
theorem t53019_ok : checkTreeNode 12 85 10 [1,5,0,7,8,4,9,2,0,0,3] [] [] t53019 = true := by
  decide +kernel
def t53018 : CertTree := (.conflictDup 0 3 3 5)
theorem t53018_ok : checkTreeNode 12 85 10 [1,5,9,7,8,4,0,2,0,0,3] [] [] t53018 = true := by
  decide +kernel
def t53017 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t53017_ok : checkTreeNode 12 85 10 [1,5,0,7,8,4,0,2,0,0,3] [9] [] t53017 = true := by
  decide +kernel
def t53016 : CertTree := (.conflictDup 7 9 9 11)
theorem t53016_ok : checkTreeNode 12 85 10 [1,5,7,0,0,4,0,2,9,8,3] [] [] t53016 = true := by
  decide +kernel
def t53015 : CertTree := (.conflictDup 6 8 9 11)
theorem t53015_ok : checkTreeNode 12 85 10 [1,5,7,0,0,4,9,2,0,8,3] [] [] t53015 = true := by
  decide +kernel
def t53014 : CertTree := (.conflictDup 0 3 4 6)
theorem t53014_ok : checkTreeNode 12 85 10 [1,5,7,0,9,4,0,2,0,8,3] [] [] t53014 = true := by
  decide +kernel
def t53013 : CertTree := (.branch false t89061 [(4,t89062),(6,t89063),(8,t89064)])
theorem t53013_ok : checkTreeNode 12 85 10 [1,5,7,9,0,4,0,2,0,8,3] [] [] t53013 = true := by
  dsimp only [t53013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89061_ok,t89062_ok,t89063_ok,t89064_ok]
  decide +kernel
def t53012 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t53012_ok : checkTreeNode 12 85 10 [1,5,7,0,0,4,0,2,0,8,3] [9] [] t53012 = true := by
  decide +kernel
def t28146 : CertTree := (.dual 10000 [(122,p 0x1728e610728d1883122082),(488,p 0x1120e60e728d1883122082),(488,p 0x1120e60e728d10830e1882),(487,p 0x890730d10830e1882),(610,p 0x88e730910830e1882)] [])
theorem t28146_ok : checkTreeNode 12 85 9 [1,0,5,0,7,4,0,2,8,6,3] [] [] t28146 = true := by
  decide +kernel
def t28145 : CertTree := (.dual 10005 [(429,p 0x5cb4a05a4e2d2616929120831a3082),(238,p 0x5cb4a05a4e2d261692911883162882),(285,p 0x10840a1082),(1619,p 0xa1082)] [])
theorem t28145_ok : checkTreeNode 12 85 9 [1,0,5,0,7,4,8,2,0,6,3] [] [] t28145 = true := by
  decide +kernel
def t28144 : CertTree := (.dual 16 [(1,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282241cc1ce5122082)] [])
theorem t28144_ok : checkTreeNode 12 85 9 [1,0,5,8,7,4,0,2,0,6,3] [] [] t28144 = true := by
  decide +kernel
def t28143 : CertTree := (.conflictDup 0 2 9 11)
theorem t28143_ok : checkTreeNode 12 85 9 [1,8,5,0,7,4,0,2,0,6,3] [] [] t28143 = true := by
  decide +kernel
def t28142 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t28142_ok : checkTreeNode 12 85 9 [1,0,5,0,7,4,0,2,0,6,3] [8] [] t28142 = true := by
  decide +kernel
def t28141 : CertTree := (.dual 48 [(2,p 0x1724e622394818a3162882),(1,p 0x1320e61e314814a3122082),(2,p 0x890730f18a4122082),(3,p 0x88e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t28141_ok : checkTreeNode 12 85 9 [1,0,5,7,0,4,0,2,8,6,3] [] [] t28141 = true := by
  decide +kernel
def t28140 : CertTree := (.conflictDup 2 4 5 7)
theorem t28140_ok : checkTreeNode 12 85 9 [1,0,5,7,0,4,8,2,0,6,3] [] [] t28140 = true := by
  decide +kernel
def t28139 : CertTree := (.conflictDup 2 4 4 6)
theorem t28139_ok : checkTreeNode 12 85 9 [1,0,5,7,8,4,0,2,0,6,3] [] [] t28139 = true := by
  decide +kernel
def t28138 : CertTree := (.conflictDup 0 2 9 11)
theorem t28138_ok : checkTreeNode 12 85 9 [1,8,5,7,0,4,0,2,0,6,3] [] [] t28138 = true := by
  decide +kernel
def t28137 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t28137_ok : checkTreeNode 12 85 9 [1,0,5,7,0,4,0,2,0,6,3] [8] [] t28137 = true := by
  decide +kernel
def t28136 : CertTree := (.advance 9 11 t53063)
theorem t28136_ok : checkTreeNode 12 85 9 [1,7,5,0,0,4,0,2,0,6,3] [] [] t28136 = true := by
  dsimp only [t28136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53063_ok]
  decide +kernel
def t28135 : CertTree := (.branch false t53058 [(3,t53059),(6,t53060),(8,t53061),(9,t53062)])
theorem t28135_ok : checkTreeNode 12 85 9 [1,7,5,0,6,4,0,2,0,0,3] [] [] t28135 = true := by
  dsimp only [t28135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53058_ok,t53059_ok,t53060_ok,t53061_ok,t53062_ok]
  decide +kernel
def t28134 : CertTree := (.conflictDup 1 3 9 11)
theorem t28134_ok : checkTreeNode 12 85 9 [1,6,5,0,0,4,0,2,0,8,3] [] [] t28134 = true := by
  decide +kernel
def t28133 : CertTree := (.dual 50 [(5,p 0x172d4916a41324e62268a41842082102),(1,p 0x172d4916a41320e61a68841842082102),(1,p 0x172d4916a41320e61a58841842082102),(4,p 0x2d4a1a2108)] [])
theorem t28133_ok : checkTreeNode 12 85 9 [1,6,5,0,0,4,0,2,8,0,3] [] [] t28133 = true := by
  decide +kernel
def t28132 : CertTree := (.conflictDup 0 3 5 7)
theorem t28132_ok : checkTreeNode 12 85 9 [1,6,5,0,0,4,8,2,0,0,3] [] [] t28132 = true := by
  decide +kernel
def t28131 : CertTree := (.conflictDup 0 3 4 6)
theorem t28131_ok : checkTreeNode 12 85 9 [1,6,5,0,8,4,0,2,0,0,3] [] [] t28131 = true := by
  decide +kernel
def t28130 : CertTree := (.dual 10001 [(1667,p 0x5d729282241cc3462902946),(833,p 0xba64a50448398314a)] [])
theorem t28130_ok : checkTreeNode 12 85 9 [1,6,5,8,0,4,0,2,0,0,3] [] [] t28130 = true := by
  decide +kernel
def t28129 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t28129_ok : checkTreeNode 12 85 9 [1,6,5,0,0,4,0,2,0,0,3] [8] [] t28129 = true := by
  decide +kernel
def t28128 : CertTree := (.conflictDup 7 9 9 11)
theorem t28128_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,0,2,8,7,3] [] [] t28128 = true := by
  decide +kernel
def t28127 : CertTree := (.conflictDup 6 8 9 11)
theorem t28127_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,8,2,0,7,3] [] [] t28127 = true := by
  decide +kernel
def t28126 : CertTree := (.branch false t53053 [(2,t53054),(3,t53055),(6,t53056),(8,t53057)])
theorem t28126_ok : checkTreeNode 12 85 9 [1,5,0,0,8,4,0,2,0,7,3] [] [] t28126 = true := by
  dsimp only [t28126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53053_ok,t53054_ok,t53055_ok,t53056_ok,t53057_ok]
  decide +kernel
def t28125 : CertTree := (.branch false t53048 [(2,t53049),(4,t53050),(6,t53051),(8,t53052)])
theorem t28125_ok : checkTreeNode 12 85 9 [1,5,0,8,0,4,0,2,0,7,3] [] [] t28125 = true := by
  dsimp only [t28125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53048_ok,t53049_ok,t53050_ok,t53051_ok,t53052_ok]
  decide +kernel
def t28124 : CertTree := (.branch false t53043 [(3,t53044),(4,t53045),(6,t53046),(8,t53047)])
theorem t28124_ok : checkTreeNode 12 85 9 [1,5,8,0,0,4,0,2,0,7,3] [] [] t28124 = true := by
  dsimp only [t28124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53043_ok,t53044_ok,t53045_ok,t53046_ok,t53047_ok]
  decide +kernel
def t28123 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t28123_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,0,2,0,7,3] [8] [] t28123 = true := by
  decide +kernel
def t28122 : CertTree := (.dual 4 [(1,p 0x2241cc34d24318818c2)] [])
theorem t28122_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,0,2,7,8,3] [] [] t28122 = true := by
  decide +kernel
def t28121 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t28121_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,8,2,7,0,3] [] [] t28121 = true := by
  decide +kernel
def t28120 : CertTree := (.advance 7 9 t53042)
theorem t28120_ok : checkTreeNode 12 85 9 [1,5,0,0,8,4,0,2,7,0,3] [] [] t28120 = true := by
  dsimp only [t28120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53042_ok]
  decide +kernel
def t28119 : CertTree := (.dual 9997 [(333,p 0x172d4916a4172ce626414834618830c2),(1000,p 0x172d4916a41320e61a314824418820c2),(667,p 0xa528294a)] [])
theorem t28119_ok : checkTreeNode 12 85 9 [1,5,0,8,0,4,0,2,7,0,3] [] [] t28119 = true := by
  decide +kernel
def t28118 : CertTree := (.dual 50 [(5,p 0x172d4916a41324e62268a41842082102),(1,p 0x172d4916a41320e61a68841842082102),(1,p 0x172d4916a41320e61a58841842082102),(4,p 0x2d4a1a2108)] [])
theorem t28118_ok : checkTreeNode 12 85 9 [1,5,8,0,0,4,0,2,7,0,3] [] [] t28118 = true := by
  decide +kernel
def t28117 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t28117_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,0,2,7,0,3] [8] [] t28117 = true := by
  decide +kernel
def t28116 : CertTree := (.conflictDup 4 6 9 11)
theorem t28116_ok : checkTreeNode 12 85 9 [1,5,0,0,7,4,0,2,0,8,3] [] [] t28116 = true := by
  decide +kernel
def t28115 : CertTree := (.branch false t53037 [(2,t53038),(3,t53039),(6,t53040),(9,t53041)])
theorem t28115_ok : checkTreeNode 12 85 9 [1,5,0,0,7,4,0,2,8,0,3] [] [] t28115 = true := by
  dsimp only [t28115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53037_ok,t53038_ok,t53039_ok,t53040_ok,t53041_ok]
  decide +kernel
def t28114 : CertTree := (.dual 10000 [(149,p 0x175cb4a05a4e2d261292913c618830c2),(299,p 0x175cb4a05a4e2d2612929134518828c2),(149,p 0x175cb4a05a4e292612929134518828c2),(1194,p 0x2e992940b1c318818c2)] [])
theorem t28114_ok : checkTreeNode 12 85 9 [1,5,0,0,7,4,8,2,0,0,3] [] [] t28114 = true := by
  decide +kernel
def t28113 : CertTree := (.branch false t53032 [(2,t53033),(6,t53034),(8,t53035),(9,t53036)])
theorem t28113_ok : checkTreeNode 12 85 9 [1,5,0,8,7,4,0,2,0,0,3] [] [] t28113 = true := by
  dsimp only [t28113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53032_ok,t53033_ok,t53034_ok,t53035_ok,t53036_ok]
  decide +kernel
def t28112 : CertTree := (.branch false t53027 [(3,t53028),(6,t53029),(8,t53030),(9,t53031)])
theorem t28112_ok : checkTreeNode 12 85 9 [1,5,8,0,7,4,0,2,0,0,3] [] [] t28112 = true := by
  dsimp only [t28112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53027_ok,t53028_ok,t53029_ok,t53030_ok,t53031_ok]
  decide +kernel
def t28111 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t28111_ok : checkTreeNode 12 85 9 [1,5,0,0,7,4,0,2,0,0,3] [8] [] t28111 = true := by
  decide +kernel
def t28110 : CertTree := (.branch false t53022 [(2,t53023),(4,t53024),(6,t53025),(8,t53026)])
theorem t28110_ok : checkTreeNode 12 85 9 [1,5,0,7,0,4,0,2,0,8,3] [] [] t28110 = true := by
  dsimp only [t28110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53022_ok,t53023_ok,t53024_ok,t53025_ok,t53026_ok]
  decide +kernel
def t28109 : CertTree := (.dual 9997 [(333,p 0x172d4916a4172ce626414834618830c2),(1000,p 0x172d4916a41320e61a314824418820c2),(667,p 0xa528294a)] [])
theorem t28109_ok : checkTreeNode 12 85 9 [1,5,0,7,0,4,0,2,8,0,3] [] [] t28109 = true := by
  decide +kernel
def t28108 : CertTree := (.dual 10000 [(588,p 0x175cb4a05a4e292622414834518828c2),(294,p 0x175cb4a04a4e252622314824418820c2),(589,p 0x174c94a0314a24318818c2),(1764,p 0x5294)] [])
theorem t28108_ok : checkTreeNode 12 85 9 [1,5,0,7,0,4,8,2,0,0,3] [] [] t28108 = true := by
  decide +kernel
def t28107 : CertTree := (.branch false t53017 [(2,t53018),(6,t53019),(8,t53020),(9,t53021)])
theorem t28107_ok : checkTreeNode 12 85 9 [1,5,0,7,8,4,0,2,0,0,3] [] [] t28107 = true := by
  dsimp only [t28107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53017_ok,t53018_ok,t53019_ok,t53020_ok,t53021_ok]
  decide +kernel
def t28106 : CertTree := (.dual 10001 [(1667,p 0x5d729282241cc3462902946),(833,p 0xba64a50448398314a)] [])
theorem t28106_ok : checkTreeNode 12 85 9 [1,5,8,7,0,4,0,2,0,0,3] [] [] t28106 = true := by
  decide +kernel
def t28105 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t28105_ok : checkTreeNode 12 85 9 [1,5,0,7,0,4,0,2,0,0,3] [8] [] t28105 = true := by
  decide +kernel
def t28104 : CertTree := (.branch false t53012 [(3,t53013),(4,t53014),(6,t53015),(8,t53016)])
theorem t28104_ok : checkTreeNode 12 85 9 [1,5,7,0,0,4,0,2,0,8,3] [] [] t28104 = true := by
  dsimp only [t28104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53012_ok,t53013_ok,t53014_ok,t53015_ok,t53016_ok]
  decide +kernel
def t28103 : CertTree := (.dual 50 [(5,p 0x172d4916a41324e62268a41842082102),(1,p 0x172d4916a41320e61a68841842082102),(1,p 0x172d4916a41320e61a58841842082102),(4,p 0x2d4a1a2108)] [])
theorem t28103_ok : checkTreeNode 12 85 9 [1,5,7,0,0,4,0,2,8,0,3] [] [] t28103 = true := by
  decide +kernel
def t28102 : CertTree := (.conflictDup 1 3 5 7)
theorem t28102_ok : checkTreeNode 12 85 9 [1,5,7,0,0,4,8,2,0,0,3] [] [] t28102 = true := by
  decide +kernel
def t28101 : CertTree := (.conflictDup 1 3 4 6)
theorem t28101_ok : checkTreeNode 12 85 9 [1,5,7,0,8,4,0,2,0,0,3] [] [] t28101 = true := by
  decide +kernel
def t28100 : CertTree := (.dual 10001 [(1667,p 0x5d729282241cc3462902946),(833,p 0xba64a50448398314a)] [])
theorem t28100_ok : checkTreeNode 12 85 9 [1,5,7,8,0,4,0,2,0,0,3] [] [] t28100 = true := by
  decide +kernel
def t28099 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t28099_ok : checkTreeNode 12 85 9 [1,5,7,0,0,4,0,2,0,0,3] [8] [] t28099 = true := by
  decide +kernel
def t14214 : CertTree := (.conflictDup 7 9 9 11)
theorem t14214_ok : checkTreeNode 12 85 8 [1,0,5,0,0,4,0,2,7,6,3] [] [] t14214 = true := by
  decide +kernel
def t14213 : CertTree := (.conflictDup 6 8 9 11)
theorem t14213_ok : checkTreeNode 12 85 8 [1,0,5,0,0,4,7,2,0,6,3] [] [] t14213 = true := by
  decide +kernel
def t14212 : CertTree := (.branch false t28142 [(1,t28143),(3,t28144),(6,t28145),(8,t28146)])
theorem t14212_ok : checkTreeNode 12 85 8 [1,0,5,0,7,4,0,2,0,6,3] [] [] t14212 = true := by
  dsimp only [t14212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28142_ok,t28143_ok,t28144_ok,t28145_ok,t28146_ok]
  decide +kernel
def t14211 : CertTree := (.branch false t28137 [(1,t28138),(4,t28139),(6,t28140),(8,t28141)])
theorem t14211_ok : checkTreeNode 12 85 8 [1,0,5,7,0,4,0,2,0,6,3] [] [] t14211 = true := by
  dsimp only [t14211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28137_ok,t28138_ok,t28139_ok,t28140_ok,t28141_ok]
  decide +kernel
def t14210 : CertTree := (.advance 0 2 t28136)
theorem t14210_ok : checkTreeNode 12 85 8 [1,7,5,0,0,4,0,2,0,6,3] [] [] t14210 = true := by
  dsimp only [t14210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28136_ok]
  decide +kernel
def t14209 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t14209_ok : checkTreeNode 12 85 8 [1,0,5,0,0,4,0,2,0,6,3] [7] [] t14209 = true := by
  decide +kernel
def t14208 : CertTree := (.conflictDup 4 6 9 11)
theorem t14208_ok : checkTreeNode 12 85 8 [1,0,5,0,6,4,0,2,0,7,3] [] [] t14208 = true := by
  decide +kernel
def t14207 : CertTree := (.dual 16 [(2,p 0x172d4916a41324e610728d1883122082),(1,p 0x172d490e1882)] [])
theorem t14207_ok : checkTreeNode 12 85 8 [1,0,5,0,6,4,0,2,7,0,3] [] [] t14207 = true := by
  decide +kernel
def t14206 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f1883162882),(1,p 0x5d72d2812938d1483122082),(2,p 0x2eb96940d1083122082),(3,p 0x2e5a5214840e1882),(1,p 0x5a9410840a1082)] [])
theorem t14206_ok : checkTreeNode 12 85 8 [1,0,5,0,6,4,7,2,0,0,3] [] [] t14206 = true := by
  decide +kernel
def t14205 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t14205_ok : checkTreeNode 12 85 8 [1,0,5,7,6,4,0,2,0,0,3] [] [] t14205 = true := by
  decide +kernel
def t14204 : CertTree := (.advance 0 2 t28135)
theorem t14204_ok : checkTreeNode 12 85 8 [1,7,5,0,6,4,0,2,0,0,3] [] [] t14204 = true := by
  dsimp only [t14204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28135_ok]
  decide +kernel
def t14203 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t14203_ok : checkTreeNode 12 85 8 [1,0,5,0,6,4,0,2,0,0,3] [7] [] t14203 = true := by
  decide +kernel
def t14202 : CertTree := (.branch false t28129 [(3,t28130),(4,t28131),(6,t28132),(8,t28133),(9,t28134)])
theorem t14202_ok : checkTreeNode 12 85 8 [1,6,5,0,0,4,0,2,0,0,3] [] [] t14202 = true := by
  dsimp only [t14202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28129_ok,t28130_ok,t28131_ok,t28132_ok,t28133_ok,t28134_ok]
  decide +kernel
def t14201 : CertTree := (.branch false t28123 [(2,t28124),(3,t28125),(4,t28126),(6,t28127),(8,t28128)])
theorem t14201_ok : checkTreeNode 12 85 8 [1,5,0,0,0,4,0,2,0,7,3] [] [] t14201 = true := by
  dsimp only [t14201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28123_ok,t28124_ok,t28125_ok,t28126_ok,t28127_ok,t28128_ok]
  decide +kernel
def t14200 : CertTree := (.branch false t28117 [(2,t28118),(3,t28119),(4,t28120),(6,t28121),(9,t28122)])
theorem t14200_ok : checkTreeNode 12 85 8 [1,5,0,0,0,4,0,2,7,0,3] [] [] t14200 = true := by
  dsimp only [t14200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28117_ok,t28118_ok,t28119_ok,t28120_ok,t28121_ok,t28122_ok]
  decide +kernel
def t14199 : CertTree := (.dual 9999 [(357,p 0x2eb96940b49c4a4c4512c518828c2),(357,p 0x2eb96940b49c4a4c4512c418820c2),(1429,p 0xba64a503491c318818c2),(1428,p 0xa5282108)] [])
theorem t14199_ok : checkTreeNode 12 85 8 [1,5,0,0,0,4,7,2,0,0,3] [] [] t14199 = true := by
  decide +kernel
def t14198 : CertTree := (.branch false t28111 [(2,t28112),(3,t28113),(6,t28114),(8,t28115),(9,t28116)])
theorem t14198_ok : checkTreeNode 12 85 8 [1,5,0,0,7,4,0,2,0,0,3] [] [] t14198 = true := by
  dsimp only [t14198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28111_ok,t28112_ok,t28113_ok,t28114_ok,t28115_ok,t28116_ok]
  decide +kernel
def t14197 : CertTree := (.branch false t28105 [(2,t28106),(4,t28107),(6,t28108),(8,t28109),(9,t28110)])
theorem t14197_ok : checkTreeNode 12 85 8 [1,5,0,7,0,4,0,2,0,0,3] [] [] t14197 = true := by
  dsimp only [t14197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28105_ok,t28106_ok,t28107_ok,t28108_ok,t28109_ok,t28110_ok]
  decide +kernel
def t14196 : CertTree := (.branch false t28099 [(3,t28100),(4,t28101),(6,t28102),(8,t28103),(9,t28104)])
theorem t14196_ok : checkTreeNode 12 85 8 [1,5,7,0,0,4,0,2,0,0,3] [] [] t14196 = true := by
  dsimp only [t14196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28099_ok,t28100_ok,t28101_ok,t28102_ok,t28103_ok,t28104_ok]
  decide +kernel
def t14195 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t14195_ok : checkTreeNode 12 85 8 [1,5,0,0,0,4,0,2,0,0,3] [7] [] t14195 = true := by
  decide +kernel
def t6512 : CertTree := (.branch false t14209 [(1,t14210),(3,t14211),(4,t14212),(6,t14213),(8,t14214)])
theorem t6512_ok : checkTreeNode 12 85 7 [1,0,5,0,0,4,0,2,0,6,3] [] [] t6512 = true := by
  dsimp only [t6512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14209_ok,t14210_ok,t14211_ok,t14212_ok,t14213_ok,t14214_ok]
  decide +kernel
def t6511 : CertTree := (.dual 10002 [(625,p 0x2e5a922d482649cc44d1883122082),(625,p 0x2e5a922d482641cc3cd1483122082),(313,p 0x2e5a922d482241cc34910830e1882),(312,p 0x5a9418a50e1882)] [])
theorem t6511_ok : checkTreeNode 12 85 7 [1,0,5,0,0,4,0,2,6,0,3] [] [] t6511 = true := by
  decide +kernel
def t6510 : CertTree := (.dual 10006 [(455,p 0x2eb96940b49c5a4c4d11c831a3082),(1363,p 0xbaa4a5034910830e1882)] [])
theorem t6510_ok : checkTreeNode 12 85 7 [1,0,5,0,0,4,6,2,0,0,3] [] [] t6510 = true := by
  decide +kernel
def t6509 : CertTree := (.branch false t14203 [(1,t14204),(3,t14205),(6,t14206),(8,t14207),(9,t14208)])
theorem t6509_ok : checkTreeNode 12 85 7 [1,0,5,0,6,4,0,2,0,0,3] [] [] t6509 = true := by
  dsimp only [t6509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14203_ok,t14204_ok,t14205_ok,t14206_ok,t14207_ok,t14208_ok]
  decide +kernel
def t6508 : CertTree := (.dual 10002 [(556,p 0x2eb96941324e622314818a3122082),(555,p 0x2eb96941320e61e314818a3122082),(556,p 0x175494a0890730d14a4122082)] [])
theorem t6508_ok : checkTreeNode 12 85 7 [1,0,5,6,0,4,0,2,0,0,3] [] [] t6508 = true := by
  decide +kernel
def t6507 : CertTree := (.advance 0 2 t14202)
theorem t6507_ok : checkTreeNode 12 85 7 [1,6,5,0,0,4,0,2,0,0,3] [] [] t6507 = true := by
  dsimp only [t6507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14202_ok]
  decide +kernel
def t6506 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f1883162882),(1,p 0x5d72d282641cc3cd1483122082),(2,p 0x5d72d282241cc3cd1083122082),(3,p 0x5cb4a488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t6506_ok : checkTreeNode 12 85 7 [1,0,5,0,0,4,0,2,0,0,3] [6] [] t6506 = true := by
  decide +kernel
def t6505 : CertTree := (.branch false t14195 [(2,t14196),(3,t14197),(4,t14198),(6,t14199),(8,t14200),(9,t14201)])
theorem t6505_ok : checkTreeNode 12 85 7 [1,5,0,0,0,4,0,2,0,0,3] [] [] t6505 = true := by
  dsimp only [t6505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14195_ok,t14196_ok,t14197_ok,t14198_ok,t14199_ok,t14200_ok,t14201_ok]
  decide +kernel
def t2450 : CertTree := (.branch false t6506 [(1,t6507),(3,t6508),(4,t6509),(6,t6510),(8,t6511),(9,t6512)])
theorem t2450_ok : checkTreeNode 12 85 6 [1,0,5,0,0,4,0,2,0,0,3] [] [] t2450 = true := by
  dsimp only [t2450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6506_ok,t6507_ok,t6508_ok,t6509_ok,t6510_ok,t6511_ok,t6512_ok]
  decide +kernel
def t2449 : CertTree := (.advance 0 2 t6505)
theorem t2449_ok : checkTreeNode 12 85 6 [1,5,0,0,0,4,0,2,0,0,3] [] [] t2449 = true := by
  dsimp only [t2449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6505_ok]
  decide +kernel
end Pure12L85
